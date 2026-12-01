#!/usr/bin/env python3
"""Exact finite scan for near-cube divisors of 2**m - 1; no factorization.

Every integer cube root is certified by t**3 <= M < (t+1)**3.
Only Python integer arithmetic is used.  A cube-root witness for the
NearCubeCore predicate must equal this unique integer t.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
from pathlib import Path
import platform
import resource
import sys
import time
from datetime import datetime, timezone


def integer_cube_root(n: int, upper: int | None = None) -> tuple[int, int]:
    """Integer Newton iteration starting above the real cube root."""
    if n < 0:
        raise ValueError("The scan uses only nonnegative cube-root arguments")
    if n == 0:
        return 0, 0
    x = upper if upper is not None else 1 << ((n.bit_length() + 2) // 3)
    steps = 0
    while True:
        y = (2 * x + n // (x * x)) // 3
        steps += 1
        if y >= x:
            return x, steps
        x = y


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-exponent", type=int, default=10_000)
    parser.add_argument("--cpu-budget", type=float, default=40.0)
    parser.add_argument("--memory-mib", type=int, default=200)
    parser.add_argument("--output-prefix", type=Path, default=Path("scan_10000"))
    args = parser.parse_args()
    if args.max_exponent < 1 or args.cpu_budget <= 0 or args.memory_mib < 32:
        raise ValueError("Positive scan range/budget and at least 32 MiB required")

    memory_limit = args.memory_mib * 1024 * 1024
    resource.setrlimit(resource.RLIMIT_AS, (memory_limit, memory_limit))
    hard_cpu_limit = math.ceil(args.cpu_budget) + 5
    resource.setrlimit(resource.RLIMIT_CPU, (hard_cpu_limit, hard_cpu_limit))
    started_utc = datetime.now(timezone.utc).isoformat()
    start_cpu = time.process_time()
    start_wall = time.monotonic()
    args.output_prefix.parent.mkdir(parents=True, exist_ok=True)
    csv_path = args.output_prefix.with_suffix(".csv")
    json_path = args.output_prefix.with_suffix(".json")

    names = ("scanned", "t_at_least_two", "divides", "lower_ok", "upper_ok",
             "window_ok", "odd_window_ok", "obstructions")
    counts = {name: 0 for name in names}
    by_residue = {str(r): {name: 0 for name in names} for r in range(3)}
    previous_roots: dict[int, int] = {}
    nontrivial_divisor_hits: list[dict[str, int | bool | str]] = []
    witnesses: list[dict[str, int | str]] = []
    root_digest = hashlib.sha256()
    total_newton_steps = 0
    max_newton_steps = 0
    stopping_reason = "completed_requested_range"

    with csv_path.open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(("m", "t_bits", "t_odd", "divides", "lower_ok",
                         "upper_ok", "window_ok", "near_cube_core"))
        for m in range(1, args.max_exponent + 1):
            if time.process_time() - start_cpu >= args.cpu_budget:
                stopping_reason = "cpu_budget_reached"
                break
            M = (1 << m) - 1
            residue = m % 3
            # M(m)=8*M(m-3)+7.  The previous certified root makes this
            # a strict upper bound, usually within two of the new root.
            upper = (2 * previous_roots[residue] + 2
                     if residue in previous_roots else None)
            t, steps = integer_cube_root(M, upper)
            t2 = t * t
            t3 = t2 * t
            root_certified = t3 <= M < (t + 1) ** 3
            if not root_certified:
                raise ArithmeticError(f"Integer cube-root certificate failed at m={m}")
            previous_roots[residue] = t
            total_newton_steps += steps
            max_newton_steps = max(max_newton_steps, steps)

            divides = M % t == 0
            lower_ok = t3 + t2 + t <= M
            upper_ok = M * M < (t * (t + 1)) ** 3
            window_ok = t >= 2 and t < M and lower_ok and upper_ok
            core = window_ok and divides
            flags = {
                "scanned": True,
                "t_at_least_two": t >= 2,
                "divides": divides,
                "lower_ok": lower_ok,
                "upper_ok": upper_ok,
                "window_ok": window_ok,
                "odd_window_ok": window_ok and bool(t % 2),
                "obstructions": core,
            }
            for name, flag in flags.items():
                counts[name] += int(flag)
                by_residue[str(residue)][name] += int(flag)

            t_bytes = t.to_bytes((t.bit_length() + 7) // 8, "big")
            root_digest.update(m.to_bytes(8, "big"))
            root_digest.update(len(t_bytes).to_bytes(8, "big"))
            root_digest.update(t_bytes)
            writer.writerow((m, t.bit_length(), t % 2, int(divides), int(lower_ok),
                             int(upper_ok), int(window_ok), int(core)))
            if divides and t >= 2 and residue != 0:
                nontrivial_divisor_hits.append({
                    "m": m, "M": str(M), "t": str(t), "quotient": str(M // t),
                    "lower_ok": lower_ok, "upper_ok": upper_ok,
                    "M_minus_lower": str(M - (t3 + t2 + t)),
                    "upper_minus_M_squared": str((t * (t + 1)) ** 3 - M * M),
                })
            if core:
                witnesses.append({
                    "m": m, "M": str(M), "t": str(t), "quotient": str(M // t),
                    "M_minus_lower": str(M - (t3 + t2 + t)),
                    "upper_minus_M_squared": str((t * (t + 1)) ** 3 - M * M),
                })

    summary = {
        "problem": "NearCubeCore(2**m-1), exact finite computation",
        "requested_range": [1, args.max_exponent],
        "completed_range": [1, counts["scanned"]],
        "complete": counts["scanned"] == args.max_exponent,
        "stopping_reason": stopping_reason,
        "counts": counts,
        "counts_by_m_mod_3": by_residue,
        "nontrivial_cube_root_divisor_hits": nontrivial_divisor_hits,
        "obstruction_witnesses": witnesses,
        "root_certificates_verified": counts["scanned"],
        "root_digest_sha256": root_digest.hexdigest(),
        "root_digest_format": "For each m: 8-byte big-endian m, 8-byte big-endian byte length of t, unsigned big-endian t",
        "newton_total_steps": total_newton_steps,
        "newton_max_steps_per_root": max_newton_steps,
        "algorithm": "Exact Python integer Newton; upper seed 2*t_(m-3)+2; independent integer root-bracket check at every exponent",
        "factorization_used": False,
        "gmp_used": False,
        "floating_point_used_in_mathematics": False,
        "cpu_budget_seconds": args.cpu_budget,
        "memory_limit_mib": args.memory_mib,
        "cpu_seconds": round(time.process_time() - start_cpu, 6),
        "wall_seconds": round(time.monotonic() - start_wall, 6),
        "peak_rss_kb": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "started_utc": started_utc,
        "python_version": sys.version,
        "platform": platform.platform(),
        "code_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "csv_sha256": hashlib.sha256(csv_path.read_bytes()).hexdigest(),
        "scope": "Finite computational verification only; no Lean certificate and no infinite nonexistence conclusion",
    }
    json_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({
        "complete": summary["complete"], "range": summary["completed_range"],
        "counts": counts,
        "nontrivial_divisor_hit_exponents": [h["m"] for h in nontrivial_divisor_hits],
        "obstruction_witnesses": witnesses,
        "cpu_seconds": summary["cpu_seconds"],
        "wall_seconds": summary["wall_seconds"],
        "peak_rss_kb": summary["peak_rss_kb"],
        "root_digest_sha256": summary["root_digest_sha256"],
    }, indent=2))


if __name__ == "__main__":
    main()
