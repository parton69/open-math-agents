"""Replay theorem modules against an initialized official formal-conjectures checkout."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout",type=Path)
parser.add_argument("--memory",type=int,default=12288)
args = parser.parse_args()
checkout = args.checkout.resolve()
root = Path(__file__).resolve().parent
build = root / "build"
build.mkdir(exist_ok=True)
environment = dict(os.environ)
lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],cwd=checkout,text=True).strip()
paths = [str((checkout / path).resolve()) for path in lean_path.split(os.pathsep) if path]
environment["LEAN_PATH"] = os.pathsep.join([str(build), *paths])
compiler = subprocess.check_output(["lake", "env", "which", "lean"],cwd=checkout,text=True).strip()
expected = "'OMA.ComponentSearch.no_nine_odd_prime_divisors' depends on axioms: [propext, Classical.choice, Quot.sound]"
with (build/"replay.log").open("w",buffering=1) as log:
    for name in (root/"modules.txt").read_text().splitlines():
        src = root / "src" / f"{name}.lean"
        obj = build / f"{name}.olean"
        command = [compiler, "-j", "1", "-M", str(args.memory), "-R", str(src.parent), "-o", str(obj), str(src)]
        start = monotonic()
        run = subprocess.run(command, cwd=checkout, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        message = f"{name} ({monotonic()-start:.1f}s, exit {run.returncode})\n" + run.stdout
        print(message, end="", flush=True)
        log.write(message)
        if run.returncode:
            sys.exit(run.returncode)
        if name == "NineVerified" and expected not in " ".join(run.stdout.split()):
            sys.exit("Main theorem axiom audit differed from the expected result")
