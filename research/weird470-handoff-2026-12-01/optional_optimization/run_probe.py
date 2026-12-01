#!/usr/bin/env python3
"""Run an isolated, memory-limited Lean kernel probe; preserve its exact command."""
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

here = Path(__file__).resolve().parent
root = here.parent
name = sys.argv[1] if len(sys.argv) > 1 else 'PrimeSqrt'
env = os.environ.copy()
env['PATH'] = str(root / 'lean-validation/toolchain/lean-4.33.1-linux/bin') + ':' + env['PATH']
cmd = ['lake', 'env', 'lean', '--root=' + str(here), '-DautoImplicit=false',
       '-DrelaxedAutoImplicit=false', '--threads=1', '--memory=768', '--profile',
       '-o', str(here / (name + '.olean')), str(here / (name + '.lean'))]
start = time.monotonic()
with (here / (name + '.log')).open('w') as stream:
    try:
        code = subprocess.run(cmd, cwd=root / 'lean-validation/formal-conjectures',
                              env=env, stdout=stream, stderr=subprocess.STDOUT,
                              timeout=45).returncode
    except subprocess.TimeoutExpired:
        code = 124
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
result = dict(command=cmd, exit_code=code, wall_s=time.monotonic() - start,
              user_s=usage.ru_utime, max_rss_kb=usage.ru_maxrss)
(here / (name + '.metrics.json')).write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result))
sys.exit(code)
