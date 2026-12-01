#!/usr/bin/env python3
"""Deterministically inline the actual arithmetic dependencies of combined H1.

Source bytes are pinned before extraction. Selected declarations are copied
verbatim; namespace/open commands and permitted per-declaration numeric options
are supplied explicitly. No original source or build cache is changed.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

TASK = Path(__file__).resolve().parent
ROOT = TASK.parents[1]
BASE = "restored/weird470-integration/research/weird470-refinements/lean/"
PARENT_REL = "new_research/combined-reduction/Erdos470.erdos_470.parts.ii.R3.H2.R2.lean"
PARENT_SHA = "311e4b28d99a41fa09bc7fa0cf25ab3c3e3154722b6a673cde7df4dc89ddfc26"
PARENT_MODULE = "OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R2"
TARGET = "OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.H1"
DESTINATION = "proofs/Erdos470.erdos_470.parts.ii.R3.H2.R2.H1.lean"

# Inclusive line spans are deliberate: pinning source hashes makes their use
# reproducible, while retaining literal Lean declaration text and proof bodies.
SOURCES = [
    (BASE + "IannucciBound.lean",
     "3486c7faf057dae81474cef322f755189546469cc1b192d43dd6fb94664931f4",
     "WeirdAbundance", "", 2000000,
     [("BlockFree", 31, 33)]),
    (BASE + "Construction.lean",
     "4e39c4436c30a14d472c06595a17f3786aebbe4efd0f8a1fe5e150f8da689e18",
     "WeirdAbundance.Construction", "open Finset WeirdAbundance", 4000000,
     [("residue_certificate", 139, 165), ("positive_parameter_family", 169, 220)]),
    (BASE + "DyadicFamily.lean",
     "72c93f0dbfb64bb4fef03ec6574d32518173abd86f1f000ff6fa516b0ff38da5",
     "WeirdAbundance.DyadicFamily", "", 1000000,
     [("core", 16, 16)]),
    (BASE + "DyadicGeneral.lean",
     "a2860d23ed7bbabacfdd0b19363d718e460e11b1d83e491fb3238654a62cfb5e",
     "WeirdAbundance.DyadicGeneral", "open WeirdAbundance WeirdAbundance.Construction", 1000000,
     [("offset", 16, 16), ("first", 17, 17), ("second", 18, 18),
      ("excess", 19, 20), ("core_identity", 22, 26), ("residue_identity", 28, 32),
      ("x_lower_bound", 34, 38), ("residue_gap", 40, 51), ("admissible", 55, 71)]),
    ("new_research/variable_c/VariableCArithmetic.lean",
     "e27f69629db8c340dc1d749e9cac0eb0e6899112817919f308fcb5e06200118c",
     "WeirdAbundance.VariableCArithmetic", "", 1000000,
     [("arithmetic_nat", 12, 102)]),
    ("new_research/below_cube/BelowCube.lean",
     "282083306809039c03f2883ab43d3413447ddf8dc75fca4f8939aa22fc8df389",
     "WeirdAbundance.BelowCube", "open WeirdAbundance WeirdAbundance.Construction", 1000000,
     [("offset", 14, 14), ("first", 15, 15), ("second", 16, 16),
      ("excess", 17, 18), ("core_identity", 37, 40), ("cube_bound", 42, 46),
      ("x_bound", 48, 51), ("residue_gap", 53, 67), ("admissible", 70, 84)]),
    ("new_research/combined-reduction/BelowCubeArithmetic.lean",
     "8837d2ec8a3598c1b3e04d1a288cf0eb6c7a0b5f8a210cf6864150a79e5103ae",
     "WeirdAbundance.BelowCubeArithmetic", "", 1000000,
     [("arithmetic_nat", 12, 111)]),
]


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def assemble(baseline=None):
    parent = (ROOT / PARENT_REL).read_bytes()
    assert sha256(parent) == PARENT_SHA, "Exact combined parent has changed"
    chunks = [f"import {PARENT_MODULE}\nimport Mathlib\n\n", """/-!
# Arithmetic obstruction for the complementary dyadic prime-pair families

Prepared for Maurizio Parton (@parton69), ChatGPT (GPT-6 Astra Pro).
Apache-2.0. Assembled on 1 December 2026 from the separately verified
arithmetic certificates. Only declarations needed for this child are inlined.

The positive residue certificate and the two natural-number interfaces imply
the exact H1 of the combined parent. This proves neither primality nor the
remaining prime-pair infinitude hypothesis H2.
-/\n\n"""]
    manifest = {"target": TARGET, "parent": {"path": PARENT_REL, "sha256": PARENT_SHA},
                "sources": [], "excluded": [{"path": BASE + "GeneralAbundance.lean",
                "reason": "No declaration from this module is used by the arithmetic dependency closure."}]}
    for relative, expected, namespace, opens, heartbeat, spans in SOURCES:
        source = ROOT / relative
        if relative.startswith(BASE):
            if baseline is not None:
                source = Path(baseline) / relative[len(BASE):]
            elif not source.exists():
                source = (ROOT.parent / "weird470-integration-2026-11-30" /
                          "research/weird470-refinements/lean" / relative[len(BASE):])
        raw = source.read_bytes()
        assert sha256(raw) == expected, f"Pinned input changed: {relative}"
        lines = raw.decode("utf-8").splitlines()
        chunks += [f"/- Inlined from {relative}; SHA-256 {expected}. -/\n",
                   f"namespace {namespace}\n\n"]
        if opens:
            chunks.append(opens + "\n\n")
        declarations = []
        for name, first, last in spans:
            body = "\n".join(lines[first - 1:last]) + "\n"
            assert re.match(r"(?:private )?(?:def|theorem|lemma) " + re.escape(name) + r"\b", body)
            assert not re.search(r"(?m)^\s*(?:import|module|set_option|#)\b", body)
            chunks += [f"set_option maxHeartbeats {heartbeat} in\n",
                       "set_option maxRecDepth 100000 in\n", body, "\n"]
            declarations.append({"name": f"{namespace}.{name}", "first_line": first,
                                 "last_line": last, "sha256": sha256(body.encode())})
        chunks.append(f"end {namespace}\n\n")
        manifest["sources"].append({"path": relative, "sha256": expected,
                                     "declarations": declarations})
    chunks.append(f"""theorem OMA.solution : {TARGET} := by
  intro x c p q description
  rcases description with ⟨hc,window,pdef,qdef⟩ | ⟨hc,window,pdef,qdef⟩
  · exact WeirdAbundance.VariableCArithmetic.arithmetic_nat x c p q hc window pdef qdef
  · exact WeirdAbundance.BelowCubeArithmetic.arithmetic_nat x c p q hc window pdef qdef
""")
    output = "".join(chunks).encode("utf-8")
    assert len(output) < 512 * 1024
    destination = TASK / DESTINATION
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(output)
    manifest["output"] = {"path": DESTINATION, "sha256": sha256(output), "bytes": len(output)}
    (TASK / "assembly-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps(manifest["output"]), flush=True)
    return manifest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--baseline', type=Path,
                        help='Directory containing the pinned original Lean modules')
    assemble(parser.parse_args().baseline)
