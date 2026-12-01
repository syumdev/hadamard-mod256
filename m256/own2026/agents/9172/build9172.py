"""Amicable lexicographic inflation at p = 513 (G = F_27 x F_19, b = 19), order 9172 = 2004 + 14*512.
Same block types as build_amicable.py (X: M I + N D, Y2: M I - (M/2) J, Y0: A J), but assembled in int8
and checked on the group (local criterion, Lemma 4 / cpatch) instead of a dense K K^T.
Conditions on the pair (checked): M M^T + 19 N N^T = 212 I = s I (mod 256), M N^T = N M^T.
Usage (from m256/own2026): CORNER_FROM=agents/9172/corner_9172.json python3 agents/9172/build9172.py agents/9172/pair_t14.json wit/9172.packed"""
import sys, os, json, pathlib, numpy as np
ROOT = pathlib.Path(__file__).resolve().parents[2]; sys.path.insert(0, str(ROOT))
from build_dyadic import paley
from build_lex import chi_tab
from fields import Group
from corner_dfs import apply
AB = (27, 19); KIND, Q, TARGET = 'I', 2003, 9172
def main():
    am = json.load(open(sys.argv[1])); out = sys.argv[2]
    M = np.array(am['M'], dtype=np.int64); N = np.array(am['N'], dtype=np.int64); t = len(M)
    a, b = AB; p = a * b; assert p % 256 == 1
    H = paley(KIND, Q); s = len(H)
    if s + t * (p - 1) != TARGET: raise SystemExit('order arithmetic')
    if not np.array_equal(M @ N.T, N @ M.T): raise SystemExit('MN^T not symmetric')
    Gm = M @ M.T + b * (N @ N.T)
    if np.any((Gm - s * np.eye(t, dtype=np.int64)) % 256): raise SystemExit('Gram')
    typ = np.where(N != 0, 'X', np.where(M != 0, 'Y2', 'Y0'))
    if np.any((typ == 'X') & (np.abs(M) != 1)) or np.any((typ == 'Y2') & (np.abs(M) != 2)): raise SystemExit('types')
    A_fixed = np.where(typ == 'X', M, np.where(typ == 'Y2', M // 2, 1)); free = typ == 'Y0'
    cor = json.load(open(os.environ['CORNER_FROM']))['corner']
    X = apply(H, (cor['rows'], cor['rowsigns'], cor['cols'], cor['colsigns'])); del H
    A = X[:t, :t].astype(np.int64)
    if not np.all(A[~free] == A_fixed[~free]): raise SystemExit('corner mismatch')
    G = Group([a, b], [1, 1]); ca, _, _ = chi_tab(a); cb, _, _ = chi_tab(b)
    cx, cy = G.coords[:, 0], G.coords[:, 1]
    d = np.where(cx != 0, ca[cx], cb[cy]).astype(np.int64)
    neg = G.negate(np.arange(p))
    if not np.array_equal(d[neg], -d) or d.sum() != 0: raise SystemExit('D not skew / sum')
    Xg = np.arange(p); idx = np.zeros((p, p), dtype=np.int64)
    for g in range(p): idx[g] = G.plus(Xg, int(neg[g]))
    delta = np.zeros(p, np.int64); delta[0] = 1; one = np.ones(p, np.int64)
    # block word f with block[g,h] = f(h - g)
    words = [[None] * t for _ in range(t)]
    for i in range(t):
        for j in range(t):
            if typ[i, j] == 'X': f = M[i, j] * delta + N[i, j] * d
            elif typ[i, j] == 'Y2': f = M[i, j] * delta - (M[i, j] // 2) * one
            else: f = A[i, j] * one
            if not np.all(np.abs(f) == 1): raise SystemExit('block not binary')
            words[i][j] = f
    # local criterion: corr_ij(u) = sum_l sum_w k_il(w) k_jl(w+u) == (AA^T)_ij - s d_ij + s d_ij [u=0] mod 256
    AA = A @ A.T; bad = 0
    shifts = np.array([G.plus(Xg, u) for u in range(p)])          # shifts[u][w] = w + u
    for i in range(t):
        for j in range(i, t):
            c = np.zeros(p, np.int64)
            for l in range(t):
                c += words[j][l][shifts] @ words[i][l]               # c[u] = sum_w k_il(w) k_jl(w+u)
            rhs = np.full(p, AA[i, j] - (s if i == j else 0)); rhs[0] += (s if i == j else 0)
            bad += int(np.count_nonzero((c - rhs) % 256))
    print('local criterion failures', bad, flush=True)
    if bad: raise SystemExit('local criterion')
    sums = np.array([[words[i][j].sum() for j in range(t)] for i in range(t)])
    Lm = sums - A
    if np.any(Lm % 128) or np.any((Lm // 128).sum(axis=1) % 2): raise SystemExit('KR-RA / L parity')
    print('KR = R(A + 128L), L rows even: OK', flush=True)
    tp = t * p; Y = np.empty((TARGET, TARGET), dtype=np.int8)
    for i in range(t):
        for j in range(t):
            Y[i * p:(i + 1) * p, j * p:(j + 1) * p] = words[i][j][idx].astype(np.int8)
    Y[:tp, tp:] = np.repeat(X[:t, t:], p, axis=0)
    Y[tp:, :tp] = np.repeat(X[t:, :t], p, axis=1)
    Y[tp:, tp:] = X[t:, t:]
    if not np.all(np.abs(Y) == 1): raise SystemExit('assembly')
    np.packbits(Y < 0, axis=1, bitorder='little').tofile(out)
    json.dump(dict(M=M.tolist(), N=N.tolist(), A=A.tolist(), seed=[KIND, Q], corner=cor, order=TARGET, ab=list(AB)),
              open(out.replace('.packed', '.cert.json'), 'w'))
    print('built', TARGET, out)
if __name__ == '__main__': main()
