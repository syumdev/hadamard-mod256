#!/usr/bin/env python3
"""Round 9 weighted conference inflations (6652, 8156, 12532, 13556): seed conference matrix
(prime q = s-1), symmetric corner (order = rows + cols, signs on cols), patch K (t = 32, p = 65,
cyclic Z_65), Lean convention k_ij(g) = K[(-g) % p, i, j]."""
import json, os, sys, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); D = os.path.join(HERE, 'work', 'r9')
os.chdir(D); sys.path.insert(0, D)
import weighted_conference as wc
cert = json.load(open('weighted_certificates.json'))
for N, rec in cert.items():
    N = int(N); s = rec['s']; M = 128; p, h, t = wc.p, wc.h, wc.t
    r = (s - 1) % M; k = ((r - 1) // 4) % 32; w, Es, B = wc.active(k); C = wc.conference(s - 1).astype(np.int64)
    rows, cols, sg = rec['rows'], rec['cols'], rec['signs']
    d = np.ones(s, dtype=np.int64); d[cols] = sg
    order = rows + cols
    A = np.array([[d[order[a]] * C[order[a], order[b]] * d[order[b]] for b in range(t)] for a in range(t)])
    words = wc.local(); K = np.einsum('g,ij->gij', words['zero'], A); v = np.arange(p); base = 1 - (v == 0).astype(np.int64)
    for i in range(t): K[:, i, i] = base if i < h else -base
    for (name, z), E in zip(w, Es):
        ii, jj = np.nonzero(E)
        for i, j in zip(ii, jj): K[:, i, h + j] = E[i, j] * words[name]; K[:, h + j, i] = E[i, j] * words[name]
    sym = {1: '+', -1: '-', 0: '0'}
    kw = [[''.join(sym[int(K[(-g) % p, i, j])] for g in range(p)) for j in range(t)] for i in range(t)]
    R = K.sum(axis=0); Dm = R - A; assert not np.any(Dm % 64); L = Dm // 64; assert not np.any(L.sum(1) % 2)
    out = dict(N=N, s=s, q=s - 1, t=t, p=p, A=A.tolist(), order=order, d_cols=cols, d_signs=sg, k=kw, L=L.tolist())
    json.dump(out, open(os.path.join(HERE, f'conf_{N}.json'), 'w')); print('exported', N, 's', s, 'q', s - 1)

# R10 4348: seed conference matrix of order 126 over GF(125) (kit verify_4348.conference), exported
# explicitly; its exactness is re-checked in Lean by direct computation.
D10 = os.path.join(HERE, 'work', 'r10'); os.chdir(D10); sys.path.insert(0, D10)
import importlib; v48 = importlib.import_module('verify_4348')
rec = json.load(open('weighted_certificates.json'))['4348']
N = 4348; s = rec['s']; M = 128; p, h, t = v48.p, v48.h, v48.t
r = (s - 1) % M; k = ((r - 1) // 4) % 32; w, Es, B = v48.active(k); C = v48.conference(s - 1).astype(np.int64)
rows, cols, sg = rec['rows'], rec['cols'], rec['signs']; rs = rec.get('row_signs', [1] * h)
d = np.ones(s, dtype=np.int64); d[cols] = sg; d[rows] = d[rows] * np.array(rs)
order = rows + cols
A = np.array([[d[order[a]] * C[order[a], order[b]] * d[order[b]] for b in range(t)] for a in range(t)])
words = v48.local(); K = np.einsum('g,ij->gij', words['zero'], A); vv = np.arange(p); base = 1 - (vv == 0).astype(np.int64)
for i in range(t): K[:, i, i] = base if i < h else -base
for (name, z), E in zip(w, Es):
    ii, jj = np.nonzero(E)
    for i, j in zip(ii, jj): K[:, i, h + j] = E[i, j] * words[name]; K[:, h + j, i] = E[i, j] * words[name]
sym = {1: '+', -1: '-', 0: '0'}
kw = [[''.join(sym[int(K[(-g) % p, i, j])] for g in range(p)) for j in range(t)] for i in range(t)]
R = K.sum(axis=0); Dm = R - A; assert not np.any(Dm % 64); L = Dm // 64; assert not np.any(L.sum(1) % 2)
dsel = [(int(i), int(d[i])) for i in order]
out = dict(N=N, s=s, q=s - 1, t=t, p=p, A=A.tolist(), order=order, dsel=dsel, k=kw, L=L.tolist(),
           seedC=''.join(sym[int(x)] for x in C.ravel()))
json.dump(out, open(os.path.join(HERE, 'conf_4348.json'), 'w')); print('exported 4348 (explicit GF(125) conference seed)')
