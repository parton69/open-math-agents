#!/usr/bin/env python3
"""Reconstruct the frozen one-file candidate; default mode verifies its bytes.

No Lean process is run and no earlier experimental candidate is used.
"""
from pathlib import Path
import argparse
import hashlib

ROOT = Path(__file__).resolve().parent
COMPONENTS = ROOT / "components"
TARGET = (
    "Erdos470.erdos_470.variants.odd_weird_10_pow_21."
    "R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2.H2.lean"
)
PARENT = (
    "OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_"
    "R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2"
)
EXPECTED_SHA256 = "62a02a48b75d35caaf33102ca8d6c078ebcb78a858d39e908b1de24ccba00438"
EXPECTED_BYTES = 507400


def assemble():
    imports = ["import Mathlib.Tactic.NormNum.Prime"]

    def body(name):
        lines = (COMPONENTS / name).read_text().splitlines()
        for line in lines:
            if line.startswith("import Mathlib") and line not in imports:
                imports.append(line)
        return "\n".join(line for line in lines if not line.startswith("import ")) + "\n"

    parts = [body(name) for name in [
        "generic_core.lean", "valuation17_core.lean",
        "coordinate_helpers.lean", "decoder.lean",
    ]]
    parts.append(body("certified_state.lean") + "\n" + body("packed_certificate.lean"))
    parts.extend(body(name) for name in [
        "classifier_body.lean", "bridge_body.lean", "solution_body.lean",
    ])
    return (
        "import " + PARENT + "\n" + "\n".join(imports) + "\n\n"
        + (COMPONENTS / "header.txt").read_text() + "\n\n".join(parts)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Rewrite the frozen candidate")
    args = parser.parse_args()
    text = assemble()
    data = text.encode()
    digest = hashlib.sha256(data).hexdigest()
    assert len(data) == EXPECTED_BYTES, (len(data), EXPECTED_BYTES)
    assert digest == EXPECTED_SHA256, digest
    target = ROOT / "candidate" / TARGET
    if args.write:
        target.write_text(text)
    else:
        assert target.read_bytes() == data, "Saved candidate differs from reconstruction"
    print(f"source_bytes={len(data)}")
    print(f"source_sha256={digest}")
    print("byte_identical_reconstruction=true")


if __name__ == "__main__":
    main()
