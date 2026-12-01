#!/usr/bin/env python3
"""Rebuild frozen research sources in an isolated, already prepared pinned Lean project.

This is a research reproduction runner, not the Left to Solve acceptance gate.
It never changes the catalogue, toolchain, dependencies, or frozen source files.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time


def main() -> None:
    package = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--formal-conjectures', type=Path, required=True)
    parser.add_argument('--lean-bin', type=Path, required=True)
    parser.add_argument('--baseline', type=Path,
                        default=package.parent/'weird470-integration-2026-11-30/research/weird470-refinements/lean')
    parser.add_argument('--catalogue', type=Path,
                        help='Optional current open-math-agents clone, for the exact combined wrapper')
    parser.add_argument('--output', type=Path, required=True,
                        help='New isolated build/report directory; must not already contain results')
    parser.add_argument('--threads', type=int, default=1)
    parser.add_argument('--memory-mb', type=int, default=4500)
    args = parser.parse_args()
    if args.threads < 1 or args.memory_mb < 1:
        parser.error('threads and memory must be positive')
    fc = args.formal_conjectures.resolve()
    binary = args.lean_bin.resolve()
    output = args.output.resolve()
    if output.exists() and any(output.iterdir()):
        parser.error('output directory must be new or empty')
    output.mkdir(parents=True, exist_ok=True)
    build = output/'modules'
    build.mkdir()
    version = subprocess.check_output([str(binary/'lean'), '--version'], text=True).strip()
    if 'version 4.33.1' not in version:
        raise SystemExit('Expected pinned Lean 4.33.1, got: ' + version)
    lake_path = subprocess.check_output([str(binary/'lake'), 'env', 'printenv', 'LEAN_PATH'],
                                       cwd=fc, text=True).strip()
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build) + os.pathsep + lake_path
    old = args.baseline.resolve()
    research = package/'new_research'
    modules = [(name, old/(name+'.lean')) for name in
               ['IannucciBound', 'GeneralAbundance', 'Construction', 'DyadicFamily', 'DyadicGeneral']]
    modules += [(name, research/'variable_c'/(name+'.lean')) for name in
                ['VariableCArithmetic', 'VariableCPrimes', 'VariableCPolynomials', 'AuditVariableC']]
    modules += [(name, research/'below_cube'/(name+'.lean')) for name in
                ['BelowCube', 'BelowCubePrimes', 'BelowCubeAudit']]
    modules += [(name, research/'combined-reduction'/(name+'.lean')) for name in
                ['BelowCubeArithmetic', 'CombinedAudit']]
    if args.catalogue:
        parent = 'Erdos470.erdos_470.parts.ii.R3'
        child = parent+'.H2.R2'
        modules += [
            ('OMAReductions.R_'+parent.replace('.', '_'),
             args.catalogue.resolve()/'reductions'/(parent+'.lean')),
            ('OMAReductions.R_'+child.replace('.', '_'),
             research/'combined-reduction'/(child+'.lean')),
            ('CombinedBindings', research/'combined-reduction/CombinedBindings.lean')]
        child_proof = research/'combined-child/proofs'/(child+'.H1.lean')
        if child_proof.exists():
            modules.append(('CombinedChildStandaloneChecks', child_proof))
    report = {'kind': 'research reproduction, not official acceptance',
              'lean_version': version, 'formal_conjectures': str(fc), 'results': []}
    for name, source in modules:
        raw = source.read_bytes()
        dest = build/Path(*name.split('.')).with_suffix('.lean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        checked = raw
        if name == 'CombinedChildStandaloneChecks':
            checked += (b'\nexample : _root_.OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.H1 := '
                        b'_root_.OMA.solution\n#print axioms OMA.solution\n')
        dest.write_bytes(checked)
        command = [str(binary/'lean'), f'-j{args.threads}', f'-M{args.memory_mb}',
                   '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                   '-o', str(dest.with_suffix('.olean')), str(dest)]
        log = output/(name.replace('.', '_')+'.log')
        start = time.monotonic()
        with log.open('w') as stream:
            status = subprocess.run(command, cwd=build, env=env, stdout=stream,
                                    stderr=subprocess.STDOUT).returncode
        record = {'module': name, 'source': str(source), 'bytes': len(raw),
                  'sha256': hashlib.sha256(raw).hexdigest(),
                  'checked_sha256': hashlib.sha256(checked).hexdigest(), 'exit_code': status,
                  'elapsed_seconds': time.monotonic()-start, 'command': command, 'log': str(log)}
        report['results'].append(record)
        (output/'report.json').write_text(json.dumps(report, indent=2)+'\n')
        print(json.dumps(record), flush=True)
        if status:
            raise SystemExit(status)


if __name__ == '__main__':
    main()
