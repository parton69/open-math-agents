#!/usr/bin/env python3
"""Check every odd-high-exponent module sequentially with bounded memory."""
from pathlib import Path
import argparse
import json
import os
import resource
import subprocess
import time

HERE = Path(__file__).resolve().parent
PACKAGED_PROJECT = HERE.parents[1] / "lean"
SCRATCH_PROJECT = HERE.parents[1] / "prior_iannucci"
DEFAULT_PROJECT = (PACKAGED_PROJECT if PACKAGED_PROJECT.is_dir() else SCRATCH_PROJECT)
parser = argparse.ArgumentParser()
parser.add_argument("--project-directory", type=Path,
                    default=DEFAULT_PROJECT,
                    help="Lean project containing OddHighExponent.lean and its submodules.")
parser.add_argument("--lean-bin", type=Path, default=None,
                    help="Optional directory containing the pinned lean and lake executables.")
parser.add_argument("--start-index", type=int, default=0,
                    help="Resume from this module index after earlier modules were checked.")
parser.add_argument("--memory", type=int, default=4500, help="Lean memory cap in MB.")
args = parser.parse_args()
PROJECT = args.project_directory.resolve()
env = os.environ.copy()
lean_bin = args.lean_bin or HERE.parents[1] / "lean_runtime/lean-4.33.1-linux/bin"
if lean_bin.is_dir():
    env["PATH"] = str(lean_bin.resolve()) + ":" + env["PATH"]
modules = ["OddHighExponent.Core"] + json.loads((HERE / "certificate18_modules.json").read_text()) + ["OddHighExponent"]
build = PROJECT / ".lake/build/lib/lean"
(build / "OddHighExponent").mkdir(parents=True, exist_ok=True)
records = []
stats_path = HERE / "odd18_modular_build_stats.json"
if args.start_index:
    records = json.loads(stats_path.read_text())["modules"][:args.start_index]
    assert all(r["exit_code"] == 0 for r in records)
    assert [r["module"] for r in records] == modules[:args.start_index]
run_start = time.monotonic()
for module in modules[args.start_index:]:
    source = Path(module.replace(".", "/") + ".lean")
    output = build / source.with_suffix(".olean")
    start = time.monotonic()
    usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with (HERE / (module.replace(".", "_") + "_build.log")).open("w") as log:
        result = subprocess.run(["lake", "env", "lean", "-j1", f"-M{args.memory}", "-o", str(output), str(source)],
                                cwd=PROJECT, env=env, stdout=log, stderr=subprocess.STDOUT)
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    record = {"module": module, "exit_code": result.returncode,
              "elapsed_seconds": time.monotonic() - start,
              "cumulative_peak_rss_kib": usage.ru_maxrss,
              "user_seconds": usage.ru_utime - usage_before.ru_utime,
              "system_seconds": usage.ru_stime - usage_before.ru_stime}
    records.append(record)
    stats_path.write_text(json.dumps({
        "elapsed_seconds": sum(r["elapsed_seconds"] for r in records), "modules": records}, indent=2) + "\n")
    print(json.dumps(record), flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
