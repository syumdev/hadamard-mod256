#!/usr/bin/env python3
"""R12 lexicographic witnesses 5884 (seed GS order 764 over Z_191) and 7388 (seed GS order 1244
over Z_311): seed words, corner, and patch words (Lean convention k_ij(g) = K[enc(-g), i, j])."""
import json, os, sys, numpy as np, sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__)); D = os.path.join(HERE, 'work', 'r12', 'mod256_round12')
sys.path.insert(0, HERE)
import export_cp as ec
os.chdir(D); sys.path.insert(0, D)
import importlib
base = importlib.import_module('base')
group = base.group

def run(n, s, t, p, q, masks, a, b, Bmat, Wfun):
    g = int(sp.primitive_root(q)); c = np.zeros(q, dtype=int); v = 1
    for j in range(q - 1): c[v] = j % 10 + 1; v = v * g % q
    W = np.array([1 - 2 * ((m >> c) & 1) for m in masks], dtype=np.int64)
    x = np.arange(q); idx = (x[None, :] - x[:, None]) % q
    H = base.array([w[idx].astype(np.int64) for w in W], (-x) % q)
    rec = json.load(open(f'{n}.json')); rows, cols, rs, cs = rec['rows'], rec['cols'], rec['rs'], rec['cs']
    A = np.array([[rs[k] * H[rows[k], cols[l]] * cs[l] for l in range(t)] for k in range(t)])
    assert np.all((Bmat == 0) | (Bmat == A))
    da, ca, ra = group(a); db, cb, rb = group(b); rev = (ra[:, None] * b + rb).ravel()
    Wl = Wfun(da, ca, db, cb)
    K = np.repeat(A[None], p, axis=0); ii, jj = np.nonzero(Bmat); K[:, ii, jj] = Wl[:, None] * Bmat[ii, jj]
    words = [[''.join('+' if K[rev[e], i, j] == 1 else '-' for e in range(p)) for j in range(t)] for i in range(t)]
    ksum = np.array([[sum(1 if ch == '+' else -1 for ch in words[i][j]) for j in range(t)] for i in range(t)])
    Dm = ksum - A; assert not np.any(Dm % 128); L = Dm // 128; assert not np.any(L.sum(1) % 2)
    seedwords = [''.join('+' if w[(-z) % q] == 1 else '-' for z in range(q)) for w in W]   # v_k(z) = w_k(-z)
    out = dict(N=n, s=s, seed=['GS', q], t=t, p=p, group=ec.group_spec(a, b), A=A.tolist(), rows=rows, rs=rs,
               cols=cols, cs=cs, k=words, L=L.tolist(), seedwords=seedwords)
    json.dump(out, open(os.path.join(HERE, f'cp_{n}.json'), 'w')); print('exported', n)

chi = lambda cc: np.where(cc == 0, 0, np.where(cc == 1, 1, -1))
# 5884: B = conference of order 10 from F_9; W from F_19 x F_27
d9, c9, r9 = group(9); B10 = np.ones((10, 10), dtype=np.int64); B10[0, 0] = 0
B10[1:, 1:] = np.where(c9[d9] == 0, 0, np.where(c9[d9] == 1, 1, -1))
def W5884(da, ca, db, cb):
    Dw = np.where(ca[:, None] != 0, chi(ca)[:, None], chi(cb)[None, :]).ravel(); Wv = Dw.copy(); Wv[0] = 1; return Wv
run(5884, 764, 10, 513, 191, [0, 152, 222, 1718], 19, 27, B10, W5884)
B12 = np.array(json.load(open('amicable12.json'))['B'])
run(7388, 1244, 12, 513, 311, [200, 1982, 360, 188], 27, 19, B12, W5884)
