#!/usr/bin/env python3
"""Isolated official static lint, then bounded real-parent development checking.

This is not tools/check.sh acceptance. No canonical source, Lake trace or
accepted-prerequisite cache is edited. The checked source is the exact candidate
followed only by an exact-root target guard and an axiom audit.
"""
import argparse
import hashlib
import json
import os
import shutil
import signal
import subprocess
import time
from pathlib import Path

from assemble import DESTINATION, PARENT_MODULE, PARENT_REL, PARENT_SHA, ROOT, TARGET, TASK, assemble

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lint-only", action="store_true")
parser.add_argument("--timeout", type=int, default=300)
args = parser.parse_args()
manifest = assemble()
official = ROOT / "lean-validation/open-math-agents"
staging = TASK / "lint-staging"
staging.mkdir(exist_ok=True)
for path in ["tools/lint.py", "data/catalog.json", "data/extra.json",
             "reductions/Erdos470.erdos_470.parts.ii.R3.lean"]:
    source = official / path
    if source.is_file():
        dest = staging / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
parent_filename = "reductions/Erdos470.erdos_470.parts.ii.R3.H2.R2.lean"
shutil.copyfile(ROOT / PARENT_REL, staging / parent_filename)
(staging / "proofs").mkdir(exist_ok=True)
shutil.copyfile(TASK / DESTINATION, staging / DESTINATION)
lint_command = ["python3", "-I", "tools/lint.py", DESTINATION, "data/catalog.json"]
lint = subprocess.run(lint_command, cwd=staging, text=True, capture_output=True)
(TASK / "official-lint.json").write_text(lint.stdout)
(TASK / "official-lint.stderr.log").write_text(lint.stderr)
report = {"candidate": manifest["output"], "parent": manifest["parent"],
          "official_lint": {"exit_code": lint.returncode, "command": lint_command,
                            "source_sha256": hashlib.sha256((staging / "tools/lint.py").read_bytes()).hexdigest()},
          "official_platform_gate": "not_run"}
(TASK / "validation-report.json").write_text(json.dumps(report, indent=2) + "\n")
print(lint.stdout, flush=True)
if lint.returncode:
    raise SystemExit(lint.returncode)
if args.lint_only:
    raise SystemExit(0)

build = TASK / "build"
build.mkdir(exist_ok=True)
parent_build = ROOT / "new_research/combined-reduction/build"
parent_source = parent_build / "OMAReductions/R_Erdos470_erdos_470_parts_ii_R3_H2_R2.lean"
assert hashlib.sha256(parent_source.read_bytes()).hexdigest() == PARENT_SHA
assert parent_source.with_suffix(".olean").is_file(), "The real parent must be compiled first"
assert (ROOT / PARENT_REL).read_bytes() == parent_source.read_bytes()
candidate = (TASK / DESTINATION).read_bytes()
audit = ("\n\n-- Development guard and audit; absent from submitted source.\n"
         f"example : _root_.{TARGET} := _root_.OMA.solution\n"
         "#print axioms OMA.solution\n")
checked = build / "CombinedChildChecked.lean"
checked.write_bytes(candidate + audit.encode())
assert checked.read_bytes()[:len(candidate)] == candidate
env = os.environ.copy()
# There are no arithmetic-module .olean directories here: all such definitions
# must actually come from the single submitted source.
env["LEAN_PATH"] = str(parent_build) + ":" + (ROOT / "lean-validation/lean-path.txt").read_text().strip()
binary = ROOT / "lean-validation/toolchain/lean-4.33.1-linux/bin/lean"
command = [str(binary), "-j8", "-M6500", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
           "-o", str(checked.with_suffix(".olean")), str(checked)]
start = time.monotonic()
log = TASK / "real-parent-build.log"
timed_out = False
with log.open("w") as stream:
    process = subprocess.Popen(command, cwd=build, env=env, stdout=stream,
                               stderr=subprocess.STDOUT, start_new_session=True)
    try:
        code = process.wait(timeout=args.timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        os.killpg(process.pid, signal.SIGTERM)
        try:
            process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
        code = 124
record = {"command": command, "LEAN_PATH": env["LEAN_PATH"], "exit_code": code,
          "elapsed_seconds": time.monotonic() - start, "timeout_seconds": args.timeout,
          "timed_out": timed_out, "checked_source_sha256": hashlib.sha256(checked.read_bytes()).hexdigest(),
          "candidate_is_exact_prefix": True,
          "parent_olean_sha256": hashlib.sha256(parent_source.with_suffix(".olean").read_bytes()).hexdigest(),
          "log": log.read_text()}
report["real_parent_development_check"] = record
(TASK / "validation-report.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(record, indent=2), flush=True)
raise SystemExit(code)
