#!/usr/bin/env python3
"""Round 11 complex inflations 4076, 7148: seed U = C + iI (C Paley conference, prime q = s-1),
symmetric corner ids/signs, patch (Kr, Ki) with t = 16, p = 65 (cyclic Z_65);
Lean convention k_ij(g) = K[(-g) % p, i, j]."""
import json, os, sys, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); D = os.path.join(HERE, 'work', 'r11', 'mod256_round11')
os.chdir(D); sys.path.insert(0, D)
import verify_236 as v
cert = json.load(open('certificates_236.json'))
sym = {1: '+', -1: '-', 0: '0'}
for n in (4076, 7148):
    rec = cert[str(n)]; t, p = v.t, v.p; s = n // 2 - t * (p - 1)
    C = v.seed(s).astype(np.int64); ids, sign = rec['ids'], rec['signs']
    sg = np.ones(s, dtype=np.int64); sg[ids] = sign
    A = np.array([[sg[ids[a]] * C[ids[a], ids[b]] * sg[ids[b]] for b in range(t)] for a in range(t)])
    Kr, Ki = v.local(A.astype(np.int8)); Kr = np.asarray(Kr, dtype=np.int64); Ki = np.asarray(Ki, dtype=np.int64)
    kr = [[''.join(sym[int(Kr[(-g) % p, i, j])] for g in range(p)) for j in range(t)] for i in range(t)]
    ki = [[''.join(sym[int(Ki[(-g) % p, i, j])] for g in range(p)) for j in range(t)] for i in range(t)]
    Dr = Kr.sum(0) - A; Di = Ki.sum(0) - np.eye(t, dtype=np.int64)
    assert not np.any(Dr % 64) and not np.any(Di % 64)
    Lr, Li = Dr // 64, Di // 64
    assert not np.any(Lr.sum(1) % 2) and not np.any(Li.sum(1) % 2), 'parity'
    out = dict(N=n, s=s, q=s - 1, t=t, p=p, A=A.tolist(), ids=ids, signs=sign, kr=kr, ki=ki, Lr=Lr.tolist(), Li=Li.tolist())
    json.dump(out, open(os.path.join(HERE, f'cx_{n}.json'), 'w')); print('exported', n, 's', s, 'q', s - 1)
