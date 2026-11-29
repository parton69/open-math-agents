"""Check the seven finite-certificate modules against an initialized Lean project."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

MODULES = (
    "PackedDualCore", "PackedVariationData", "PackedVariationVerified",
    "PackedNearData", "PackedNearVerified", "CoefficientExtraction", "DualCore",
)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="pinned formal-conjectures checkout")
    project = parser.parse_args().project.resolve()
    directory = Path(__file__).resolve().parent
    def lake(*args):
        return subprocess.check_output(["lake", "env", *args], cwd=project, text=True).strip()
    lean = lake("which", "lean")
    dependencies = lake("printenv", "LEAN_PATH")
    with TemporaryDirectory(prefix="carry-lean-") as products:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([products, dependencies]))
        for module in MODULES:
            print(f"Checking {module}", flush=True)
            subprocess.run([lean, "-j", "1", "-M", "12500", "-R", str(directory),
                            "-o", str(Path(products) / (module + ".olean")),
                            str(directory / (module + ".lean"))],
                           cwd=project, env=env, check=True)
