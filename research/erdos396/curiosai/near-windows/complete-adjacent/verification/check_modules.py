"""Check the selected local Lean sources against a pinned Formal Conjectures checkout."""
import argparse
import os
from pathlib import Path
import subprocess


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout", type=Path)
parser.add_argument("build", type=Path)
parser.add_argument("files", type=Path, nargs="+")
parser.add_argument("--imports", type=Path, action="append", default=[])
args = parser.parse_args()
checkout = args.checkout.resolve()
build = args.build.resolve()
build.mkdir(parents=True, exist_ok=True)


def lake(*args):
    return subprocess.check_output(["lake", "env", *args], cwd=checkout, text=True).strip()


lean = lake("which", "lean")
libraries = [str(build), *(str(p.resolve()) for p in args.imports)]
libraries.extend(str((checkout / p).resolve()) for p in lake("printenv", "LEAN_PATH").split(os.pathsep) if p)
for file in args.files:
    src = file.resolve()
    print(src.name, flush=True)
    subprocess.run(
        ["nice", "-n", "15", "/usr/bin/time", "-f", "seconds=%e peak_kib=%M",
         lean, "-j", "1", "-M", "7500", "-R", str(src.parent), "-o", str(build / (src.stem + ".olean")), str(src)],
        env=dict(os.environ, LEAN_PATH=os.pathsep.join(libraries)), cwd=checkout, check=True,
    )
