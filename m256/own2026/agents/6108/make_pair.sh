#!/bin/bash
# Deterministic rebuild of the t=32 amicable pair for 6108 (run from agents/6108).
# 1) block-diagonal t=16 (x=2,y=5) pair from our own t=8 pair ../../amicable_t8_x2_y5.json
# 2) doubling: K = H2 (x) M1, N = H2 (x) N1, SAT for the signed permutation E (CaDiCaL), M = K + 2E
set -e
python3 - <<'PY'
import json, numpy as np
d=json.load(open('../../amicable_t8_x2_y5.json')); M=np.array(d['M']); N=np.array(d['N']); Z=np.zeros((8,8),dtype=int)
json.dump(dict(M=np.block([[M,Z],[Z,M]]).tolist(),N=np.block([[N,Z],[Z,N]]).tolist()),open('pair16_x2y5_diag.json','w'))
PY
python3 satE.py pair16_x2y5_diag.json e32.cnf
cadical -q e32.cnf > e32.out || true
python3 decodeE.py e32.cnf.map.json e32.out pair_t32_dbl.json
python3 -c "import json;d=json.load(open('pair_t32_dbl.json'));json.dump(dict(t=32,x=4,y=11,M=d['M'],N=d['N']),open('amicable_t32_x4_y11.json','w'))"
shasum -a 256 amicable_t32_x4_y11.json
