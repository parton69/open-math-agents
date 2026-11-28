"""Compile the intermediate digit theorem in a fresh directory against the event pin."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

LAND_REVISION = "2c0f2bbbbba46f82011a232233bd0c852c197439"
FORMAL_REVISION = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MERTENS_MODULES = [
    "MertensSource", "Mertens", "CharacterPartialSums", "LFunctionLink",
    "CharacterMertens", "MertensAPProof", "CharacterSums", "MertensAP",
]
RESEARCH_MODULES = [
    "QuadraticInterval", "SummedError", "ProgressionDigit", "MertensBand",
    "ClassDigitDensity", "Audit",
]


def git_text(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True)


def source(land, module):
    return git_text(land, "show", f"{LAND_REVISION}:{module}.lean")


def prepare(land, build):
    analytic = build / "Erdos727" / "Analytic"
    analytic.mkdir(parents=True)
    names = []

    def add_module(name, text):
        (build / (name + ".lean")).write_text(text)
        names.append(name)

    add_module("Erdos727/AxiomCheck", source(land, "Erdos727/AxiomCheck"))
    name = "Erdos727/Analytic/WeylSum"
    original = source(land, name)
    add_module(name, re.sub(r"\bite_eq_right\b", "if_neg", original))
    original = source(land, "Erdos727/Analytic/DigitFourier")
    prefix, _, tail = original.partition("/-- Auxiliary: the Fourier coefficient")
    if not tail:
        raise RuntimeError("The expected end of the Fourier inversion section is missing.")
    prefix = prefix.replace("import Erdos727.DigitSets\n", "")
    add_module("Erdos727/Analytic/Inversion", prefix + "\nend Erdos727\n")

    for module in MERTENS_MODULES:
        name = f"Erdos727/Analytic/{module}"
        original = source(land, name)
        if module == "MertensSource":
            _, separator, body = original.partition("@[expose] public section")
            if not separator:
                raise RuntimeError("The expected Mertens module header is missing.")
            original = "import Mathlib\n" + body
        original = re.sub(r"\bite_eq_right\b", "if_neg", original)
        original = re.sub(r"\bite_eq_left\b", "if_pos", original)
        add_module(name, original)

    for name in RESEARCH_MODULES:
        shutil.copy(Path(__file__).with_name(name + ".lean"), build)
        names.append(name)
    return names


def build_all(formal, land, build):
    if git_text(formal, "rev-parse", "HEAD").strip() != FORMAL_REVISION:
        raise RuntimeError(f"The event checkout must have HEAD {FORMAL_REVISION}.")
    modules = prepare(land, build)
    for name in modules:
        path = build / name
        print("Checking", name, flush=True)
        subprocess.run([
            "lake", "env", "sh", "-c",
            'export LEAN_PATH="$1:${LEAN_PATH:-}"; '
            'exec lean --threads=2 --memory=8000 -R "$1" -o "$2.olean" "$2.lean"',
            "verify", str(build), str(path),
        ], cwd=formal, check=True, timeout=300)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal", type=Path, help="initialized, built event FormalConjectures checkout")
    parser.add_argument("land", type=Path, help="local git clone of beetree/math_erdos_727")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="erdos396-analytic-") as directory:
        build_all(args.formal.resolve(), args.land.resolve(), Path(directory))


if __name__ == "__main__":
    main()
