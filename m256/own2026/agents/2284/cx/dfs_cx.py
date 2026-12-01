"""Exact DFS for the t = 12 Gaussian coefficient pair (M, N) of a Round-11-type complex inflation
for 2284 = 2*(374 + 12*64) (p = 65, D = lex character on F5 x F13, seed: Paley conference q = 373).
Requirements (exact, both orientations): M M* = 14 I, N N* = 8 I, M N* + N M* = 0,
M* M = 14 I, N* N = 8 I, M* N + N* M = 0.
Ansatz: N = c * (B (x) H2) with B a 6x6 weighing matrix W(6,4) (zero diagonal), c in {1, i};
support per row of M: diagonal (M_ii = i - z_i), the two entries of the sigma-block (F: +-1 +- i),
lex positions = supp N (M real +-1), partner within the pair = 0.  Re(M) symmetric off the diagonal.
Row-by-row DFS over all 2^13 row candidates with exact pairwise constraints; columns checked at leaves."""
import itertools, sys, json, numpy as np
H2 = np.array([[1, 1], [1, -1]])
def w64_all():
    out = []; rows = []
    for v in itertools.product([-1, 0, 1], repeat=6):
        if sum(x != 0 for x in v) == 4: rows.append(np.array(v))
    # DFS for B with zero diag, B B^T = 4I, B^T B = 4I
    byz = {}
    for r in rows:
        z = tuple(np.nonzero(r == 0)[0]); byz.setdefault(z, []).append(r)
    def rec(i, acc, used_partner):
        if i == 6:
            B = np.array(acc)
            if np.array_equal(B.T @ B, 4 * np.eye(6, dtype=int)): out.append(B)
            return len(out) >= LIM
        for z, rs in byz.items():
            if i not in z: continue
            for r in rs:
                if all(int(r @ a) == 0 for a in acc):
                    if rec(i + 1, acc + [r], used_partner): return True
        return False
    rec(0, [], None); return out
LIM = int(sys.argv[1]) if len(sys.argv) > 1 else 40
Bs = w64_all(); print('W(6,4) found', len(Bs), flush=True)
t = 12
def solve(B, c):
    Nm = c * np.kron(B, H2).astype(complex)
    sig = [int(np.nonzero((B[k] == 0) & (np.arange(6) != k))[0][0]) for k in range(6)]
    typ = np.zeros((t, t), int)  # 0 zero 1 diag 2 F 3 lex
    for i in range(t):
        k = i // 2
        for j in range(t):
            l = j // 2
            if i == j: typ[i, j] = 1
            elif l == k: typ[i, j] = 0
            elif l == sig[k]: typ[i, j] = 2
            else: typ[i, j] = 3
    if not np.array_equal(typ == 2, (typ == 2).T): return None
    sols = []
    M = np.zeros((t, t), complex)
    base = {}
    for i in range(t):
        lex = np.nonzero(typ[i] == 3)[0]; Fp = np.nonzero(typ[i] == 2)[0]
        rows = []
        for zb in (1, -1):
            for lb in itertools.product((1, -1), repeat=len(lex)):
                for fr in itertools.product((1, -1), repeat=2):
                    for fi in itertools.product((1, -1), repeat=2):
                        r = np.zeros(t, complex); r[i] = -zb + 1j; r[lex] = lb; r[Fp] = np.array(fr) + 1j * np.array(fi); rows.append(r)
        base[i] = np.array(rows)
    def cands(i):
        C = base[i]; ok = np.ones(len(C), bool)
        for j in range(i):
            if typ[i, j] in (2, 3): ok &= C[:, j].real == M[j, i].real
        return C[ok]
    nodes = [0]
    def rec(i):
        nodes[0] += 1
        if nodes[0] > 2_000_000: return True
        if nodes[0] % 20000 == 0: print('  nodes', nodes[0], 'depth', i, flush=True)
        if i == t:
            if np.allclose(M.conj().T @ M, 14 * np.eye(t)) and np.allclose(M.conj().T @ Nm + Nm.conj().T @ M, 0):
                sols.append(M.copy()); return True
            return False
        C = cands(i)
        if len(C) == 0: return False
        ok = np.abs((C * Nm[i].conj()).sum(1).real) < 1e-9
        for j in range(i):
            ok &= np.abs((C * M[j].conj()).sum(1)) < 1e-9
            ok &= np.abs((C * Nm[j].conj()).sum(1) + (Nm[i] * M[j].conj()).sum()) < 1e-9
        for r in C[ok]:
            M[i] = r
            if rec(i + 1): return True
        M[i] = 0
        return False
    rec(0)
    return (sols[0], Nm, typ, nodes[0]) if sols else (None, None, typ, nodes[0])
for bi, B in enumerate(Bs):
    for c in (1, 1j):
        res = solve(B, c)
        if res is None: continue
        Mx, Nm, typ, nn = res
        print('B', bi, 'c', c, 'nodes', nn, 'found' if Mx is not None else 'none', flush=True)
        if Mx is not None:
            json.dump(dict(B=B.tolist(), c=[c.real, c.imag] if isinstance(c, complex) else [c, 0],
                           Mr=Mx.real.astype(int).tolist(), Mi=Mx.imag.astype(int).tolist(),
                           Nr=Nm.real.astype(int).tolist(), Ni=Nm.imag.astype(int).tolist(), typ=typ.tolist()),
                      open('coef_dfs.json', 'w'))
            sys.exit()
