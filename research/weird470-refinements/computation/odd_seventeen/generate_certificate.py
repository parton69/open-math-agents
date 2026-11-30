#!/usr/bin/env python3
"""Generate an untrusted certificate for OddValuation17's proved checker.

All search and pruning use exact Python integers.  This script is not trusted:
Lean's kernel checks every certificate chunk through checkCertificate_sound.
The checker and its mathematical soundness proof are adapted from the user's
H4 proof, fork branch oma/odd-weird-high-three-h4-20261130, commit
1b81fbe61039251277bd4d4595c85d8e7bb724af.
"""
from functools import cache
from pathlib import Path
from math import isqrt
import argparse
import json
import sys
import time

sys.setrecursionlimit(100000)
HERE = Path(__file__).resolve().parent
PACKAGED_PROJECT = HERE.parents[1] / "lean"
SCRATCH_PROJECT = HERE.parents[1] / "prior_iannucci"
DEFAULT_PROJECT = (PACKAGED_PROJECT if PACKAGED_PROJECT.is_dir() else SCRATCH_PROJECT)
A = 17
CAP = (10**21 + 3**A - 1) // 3**A
DEN = 3**A - 1
NUM = 4 * 3**(A - 1)
CHUNK_SIZE = 180
BATCH_SIZE = 8
EXCEPTION_COFACTORS = frozenset({4557526410415, 5777583543925, 7551810306865})
exception_hits = []
counts = {"states": 0, "done": 0, "prime": 0, "exponent": 0, "jump": 0}
chunks = []
maximum_prime = 0
max_depth = 0


@cache
def tail_minimum(p, r):
    if r == 0:
        return 1
    if r == 1:
        return p * p
    return p * tail_minimum(p + 2, r - 1)


@cache
def tail_num(p, r):
    return 1 if r == 0 else p * tail_num(p + 2, r - 1)


@cache
def tail_den(p, r):
    return 1 if r == 0 else (p - 1) * tail_den(p + 2, r - 1)


def sigma_power(p, e):
    return (p**(e + 1) - 1) // (p - 1)


@cache
def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))


def lean_state(st):
    return "(State." + " ".join(map(str, st)) + ")"


def done(st):
    if st[0] == "search":
        _, n, s, p, r = st
        closed_by_bound = (CAP <= n * tail_minimum(p, r)
                           or NUM * n <= DEN * s
                           or 3 * s * tail_num(p, r) <= 4 * n * tail_den(p, r))
        if closed_by_bound:
            return True
        if r == 0 and n in EXCEPTION_COFACTORS:
            exception_hits.append({"m": n, "sigma": s})
            return True
        return False
    _, n, s, p, e, r = st
    return (CAP <= n * p**e * tail_minimum(p + 2, r)
            or NUM * n * p**e <= DEN * s * sigma_power(p, e)
            or 3 * s * p * tail_num(p + 2, r)
            <= 4 * n * (p - 1) * tail_den(p + 2, r))


def jump_limit(n, s, p, r):
    """Maximal admissible odd endpoint for the checker's jump rule."""
    e = 2 if r == 1 else 1
    if NUM * n * p**e > DEN * s * sigma_power(p, e):
        return None
    # The prefix has not already crossed the upper bound: hence this is finite.
    assert NUM * n > DEN * s
    if e == 1:
        b = (DEN * s) // (NUM * n - DEN * s)
        return b if b % 2 else b - 1
    lo, hi = p, 2 * p
    while NUM * n * hi**e <= DEN * s * sigma_power(hi, e):
        lo, hi = hi, 2 * hi
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if NUM * n * mid**e <= DEN * s * sigma_power(mid, e):
            lo = mid
        else:
            hi = mid
    return lo if lo % 2 else lo - 1


def package(st, expr, size):
    if size < CHUNK_SIZE:
        return expr, size
    name = f"chunk{len(chunks)}"
    chunks.append((name, st, expr))
    return f"(S {lean_state(st)} {name})", 1


def solve(st, depth=0):
    global max_depth, maximum_prime
    counts["states"] += 1
    max_depth = max(max_depth, depth)
    maximum_prime = max(maximum_prime, st[3])
    if done(st):
        counts["done"] += 1
        return "D", 1
    if st[0] == "power":
        _, n, s, p, e, r = st
        fixed, nf = solve(("search", n * p**e, s * sigma_power(p, e), p + 2, r), depth + 1)
        higher, nh = solve(("power", n, s, p, e + 1, r), depth + 1)
        counts["exponent"] += 1
        return package(st, f"(E {fixed} {higher})", 1 + nf + nh)
    _, n, s, p, r = st
    assert r > 0, f"Unclosed final cofactor: {st}"
    b = jump_limit(n, s, p, r)
    if b is not None:
        assert b >= p and b % 2
        rest, nr = solve(("search", n, s, b + 2, r), depth + 1)
        counts["jump"] += 1
        return package(st, f"(J {b} {rest})", 1 + nr)
    skip, ns = solve(("search", n, s, p + 2, r), depth + 1)
    take, nt = solve(("power", n, s, p, 2 if r == 1 else 1, r - 1), depth + 1) if prime(p) else ("D", 1)
    counts["prime"] += 1
    return package(st, f"(P {skip} {take})", 1 + ns + nt)


def emit(name, st, expr):
    return ("set_option maxRecDepth 100000 in\n"
            "set_option maxHeartbeats 0 in\n"
            f"private def cert_{name} : Certificate := {expr}\n"
            "set_option maxRecDepth 100000 in\n"
            "set_option maxHeartbeats 0 in\n"
            f"theorem {name} : {lean_state(st)}.Closed :=\n"
            f"  checkCertificate_sound cert_{name} _ (by decide +kernel)\n\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--module-directory", type=Path,
                        default=DEFAULT_PROJECT / "OddValuation17",
                        help="Destination for the generated CertificateNNN.lean modules.")
    parser.add_argument("--combined-output", type=Path, default=None,
                        help="Optional combined certificate text; not required for the modular proof.")
    args = parser.parse_args()
    start = time.monotonic()
    roots = []
    for r in range(5, 11):
        st = ("search", 1, 1, 5, r)
        old = counts["states"]
        expr, _ = solve(st)
        roots.append((f"no_admissible{r}", st, expr))
        print(f"r={r}: {counts['states'] - old} states; {len(chunks)} chunks", flush=True)
    assert {x["m"] for x in exception_hits} == EXCEPTION_COFACTORS
    assert len(exception_hits) == 3
    output = "namespace OddValuation17\n" + "\n".join(
        "private abbrev " + x for x in
        ["D := Certificate.done", "E := Certificate.exponent", "P := Certificate.prime",
         "J := Certificate.jump", "S := Certificate.solved"]) + "\n\n"
    output += "".join(emit(*chunk) for chunk in chunks + roots)
    output += "end OddValuation17\n"
    if args.combined_output is not None:
        args.combined_output.write_text(output)
    # Compositional modules retain the same certificate and kernel checker, but
    # release elaborator memory between batches. Each module imports the previous
    # one, so every solved-state reference names an already checked theorem.
    module_dir = args.module_directory.resolve()
    module_dir.mkdir(parents=True, exist_ok=True)
    all_chunks = chunks + roots
    module_names = []
    for batch_start in range(0, len(all_chunks), BATCH_SIZE):
        batch_index = batch_start // BATCH_SIZE
        module_name = f"Certificate{batch_index:03}"
        dependency = "Core" if batch_index == 0 else f"Certificate{batch_index - 1:03}"
        module = f"import OddValuation17.{dependency}\n\nnamespace OddValuation17\n"
        module += "\n".join("private abbrev " + x for x in
            ["D := Certificate.done", "E := Certificate.exponent", "P := Certificate.prime",
             "J := Certificate.jump", "S := Certificate.solved"]) + "\n\n"
        module += "".join(emit(*chunk) for chunk in all_chunks[batch_start:batch_start + BATCH_SIZE])
        module += "end OddValuation17\n"
        (module_dir / (module_name + ".lean")).write_text(module)
        module_names.append("OddValuation17." + module_name)
    (HERE / "certificate17_modules.json").write_text(json.dumps(module_names, indent=2) + "\n")
    stats = {"exponent_threshold": A, "cofactor_bound": CAP, "window_denominator": DEN,
             "window_numerator": NUM, "chunk_size": CHUNK_SIZE,
             "chunks_per_module": BATCH_SIZE, "certificate_modules": len(module_names),
             "exception_cofactors": sorted(EXCEPTION_COFACTORS), "exception_hits": exception_hits,
             "chunks": len(chunks) + len(roots), "certificate_bytes": len(output.encode()),
             "maximum_prime_parameter": maximum_prime, "max_recursion_depth": max_depth,
             "seconds": time.monotonic() - start, **counts}
    (HERE / "certificate17_stats.json").write_text(json.dumps(stats, indent=2) + "\n")
    print(json.dumps(stats, indent=2))


if __name__ == "__main__":
    main()
