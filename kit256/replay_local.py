#!/usr/bin/env python3
"""Replay all finite modular certificate families; does not rerun discovery.
Some scripts generate packed matrices and update derived manifests. Original
archives are kept immutable. Use ordinary Python (not -O). Requires numpy/sympy.
Full pair replay is optional and documented in each round's README.
"""
import subprocess,sys
from pathlib import Path
R=Path(__file__).resolve().parent
jobs=[('initial',['mod256_final_audit.py']),('r1/mod256_research',['verify.py']),('r2/mod256_round2',['verify_border.py']),('r3/mod256_round3',['verify.py']),('r4',['verify.py']),('r5/mod256_round5',['verify.py']),('r6',['verify.py']),('r6',['dyadic_verify.py']),('r6',['verify_chains.py']),('r7',['verify_direct.py']),('r7',['-c',"import json; from oct_verify import validate; [validate(r,False) for r in json.load(open('oct_verified.json')).values()]"]),('r9',['weighted_conference.py']),('r10',['verify_4348.py']),('r10',['verify_direct_weighted.py']),('r11/mod256_round11',['verify_236.py']),('r12/mod256_round12',['solve.py','--replay']),('r12/mod256_round12',['solve7388.py','--replay']),('r12/mod256_round12',['solve5884.py','--replay']),('.', ['audit_ledger.py'])]
for d,args in jobs:
    print('REPLAY',d,*args,flush=True)
    subprocess.run([sys.executable,*args],cwd=R/d,check=True)
print('ALL LOCAL CERTIFICATE REPLAYS AND LEDGER CHECKS COMPLETED',flush=True)
