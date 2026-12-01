"""Build an MH256 witness by dyadic inflation (Round-6 dyadic family, independent code).
X = [[K, R B], [C R^T, D]] where the seed H = [[A, B], [C, D]] has corner A = H_t (dyadic skew H_t)
and K = [[H_h x W, S_h x V + I_h x Z], [S_h x V - I_h x Z, H_h^T x W^T]] on the cyclic group Z_p.
Words are given as orbit masks for the multiplier subgroup HW (W) and <HW,-1> (V, Z).
Usage: build_dyadic.py spec.json out.packed      (spec: p,h,HW,W,V,Z,residue,seed)"""
import sys, json, numpy as np, itertools as it, sympy as sp
from orbit_paf import subgroup_gen, orbits

def skew(t):
    if t == 1: return np.ones((1, 1), dtype=np.int64)
    H = skew(t // 2); return np.block([[H, H], [-H.T, H.T]])

CORNER = None
GROUP = None   # fields.Group for products of finite fields; None means cyclic Z_p

def word(p, H, mask):
    if GROUP is not None:
        return 1 - 2 * ((mask >> GROUP.lab) & 1).astype(np.int64)
    orb, lab = orbits(p, H)
    return np.array([1 - 2 * ((mask >> lab[x]) & 1) for x in range(p)], dtype=np.int64)

def diff_index(p):
    """idx[g,k] = k - g in the group"""
    if GROUP is None:
        return (np.arange(p)[None, :] - np.arange(p)[:, None]) % p
    X = np.arange(p); idx = np.zeros((p, p), dtype=np.int64)
    for g in range(p):
        idx[g] = GROUP.plus(X, int(GROUP.negate(np.array([g]))[0]))
    return idx

def circ(w):
    return w[diff_index(len(w))]

def paf(w):
    p = len(w)
    if GROUP is None:
        return np.array([int(w @ np.roll(w, -u)) for u in range(p)])
    X = np.arange(p)
    return np.array([int(w @ w[GROUP.plus(X, u)]) for u in range(p)])

def neg_index(p):
    if GROUP is None: return (-np.arange(p)) % p
    return GROUP.negate(np.arange(p))

def qr_chi(q):
    chi = np.zeros(q, dtype=np.int64)
    sq = {x * x % q for x in range(1, q)}
    for x in range(1, q): chi[x] = 1 if x in sq else -1
    return chi

def paley_pp(kind, q):
    from fields import field
    add, mul, g = field(q); sq = {int(mul[x, x]) for x in range(1, q)}
    neg = np.array([int(np.flatnonzero(add[x] == 0)[0]) for x in range(q)])
    chi = np.array([0] + [1 if x in sq else -1 for x in range(1, q)], dtype=np.int64)
    Q = np.array([[chi[add[y, neg[x]]] for y in range(q)] for x in range(q)], dtype=np.int64)
    I = np.eye(q, dtype=np.int64)
    if kind == 'I':
        s = q + 1; H = np.ones((s, s), dtype=np.int64); H[1:, 0] = -1; H[1:, 1:] = Q + I
    else:
        C = np.ones((q + 1, q + 1), dtype=np.int64); C[0, 0] = 0; C[1:, 1:] = Q; I = np.eye(q + 1, dtype=np.int64)
        H = np.block([[C + I, C - I], [C - I, -C - I]])
    if not np.array_equal(H @ H.T, len(H) * np.eye(len(H), dtype=np.int64)): raise ValueError('seed not Hadamard')
    return H

def paley(kind, q):
    if not sp.isprime(q): return paley_pp(kind, q)
    chi = qr_chi(q); Q = chi[(np.arange(q)[None, :] - np.arange(q)[:, None]) % q]; I = np.eye(q, dtype=np.int64)
    if kind == 'I':
        if q % 4 != 3: raise ValueError
        s = q + 1; H = np.ones((s, s), dtype=np.int64); H[1:, 0] = -1; H[1:, 1:] = Q + I
    else:
        if q % 4 != 1: raise ValueError
        C = np.ones((q + 1, q + 1), dtype=np.int64); C[0, 0] = 0; C[1:, 1:] = Q; I = np.eye(q + 1, dtype=np.int64)
        H = np.block([[C + I, C - I], [C - I, -C - I]])
    G = H @ H.T
    if not np.array_equal(G, len(H) * np.eye(len(H), dtype=np.int64)): raise ValueError('seed not Hadamard')
    return H

def find_corner(H, A, tries=20000, rng=np.random.default_rng(1)):
    """signed row/column permutation of H with leading t x t block equal to A."""
    t = len(A); n = len(H)
    for trial in range(tries):
        rows = rng.choice(n, t, replace=False) if trial else np.arange(t)
        for rs in it.product([1, -1], repeat=t - 1):
            sg = np.array((1,) + rs); Rw = H[rows] * sg[:, None]
            # column j of H restricted to rows, normalised by its first entry, must equal A[:,j]*A[0,j]
            norm = Rw * Rw[0]
            cols = []
            for j in range(t):
                tgt = A[:, j] * A[0, j]
                hits = np.flatnonzero(np.all(norm == tgt[:, None], axis=0))
                hits = [c for c in hits if c not in cols]
                if not hits: break
                cols.append(int(hits[0]))
            if len(cols) == t:
                rest_r = [i for i in range(n) if i not in set(rows.tolist())]
                rest_c = [j for j in range(n) if j not in set(cols)]
                X = H[np.r_[rows, rest_r]][:, np.r_[cols, rest_c]].copy()
                X[:t] *= sg[:, None]
                cs = (X[0, :t] * A[0])
                X[:, :t] *= cs[None, :]
                if np.array_equal(X[:t, :t], A):
                    global CORNER
                    CORNER = dict(rows=[int(r) for r in rows], cols=[int(c) for c in cols],
                                  rowsigns=[int(x) for x in sg], colsigns=[int(x) for x in cs])
                    return X
    raise RuntimeError('corner not found')

def main():
    spec = json.load(open(sys.argv[1])); out = sys.argv[2]
    p, h = spec['p'], spec['h']; t = 2 * h; s_res = spec['residue']
    global GROUP
    if 'qs' in spec:
        from fields import Group
        GROUP = Group(spec['qs'], spec['es']); HW = HS = None
        if GROUP.p != p: raise SystemExit('group order mismatch')
    else:
        HW = spec['HW']; HS = subgroup_gen(p, list(HW) + [p - 1])
    w = word(p, HW, spec['W']); v = word(p, HS, spec['V']); z = word(p, HS, spec['Z'])
    ng = neg_index(p)
    if not (np.array_equal(v, v[ng]) and np.array_equal(z, z[ng])): raise SystemExit('V,Z not symmetric')
    rw, rv, rz = int(w.sum()) % 256, int(v.sum()) % 256, int(z.sum()) % 256
    if rw not in (1, 129) or rv not in (1, 129) or rv != rz or (h == 1 and rw != rz): raise SystemExit(f'sum residues {rw} {rv} {rz}')
    corr = h * paf(w) + (h - 1) * paf(v) + paf(z)
    if corr[0] != t * p or np.any((corr[1:] - (t - s_res)) % 256): raise SystemExit('weighted PAF condition fails')
    print('patch conditions OK', dict(zip(*np.unique(corr[1:], return_counts=True))), flush=True)
    kind, q = spec['seed']; H = paley(kind, q); s = len(H)
    if s % 256 != s_res: raise SystemExit('seed residue mismatch')
    A = skew(t); H = find_corner(H, A)
    print('seed', kind, q, 'order', s, 'corner H_%d found' % t, flush=True)
    Hh = skew(h); S = Hh - np.eye(h, dtype=np.int64); I = np.eye(h, dtype=np.int64)
    Wc, Vc, Zc = circ(w), circ(v), circ(z)
    K = np.block([[np.kron(Hh, Wc), np.kron(S, Vc) + np.kron(I, Zc)], [np.kron(S, Vc) - np.kron(I, Zc), np.kron(Hh.T, Wc.T)]])
    B, C, D = H[:t, t:], H[t:, :t], H[t:, t:]
    X = np.block([[K, np.repeat(B, p, axis=0)], [np.repeat(C, p, axis=1), D]])
    N = s + t * (p - 1)
    if X.shape != (N, N) or not np.all(np.abs(X) == 1): raise SystemExit('assembly not binary of order N')
    np.packbits(X < 0, axis=1, bitorder='little').tofile(out)
    json.dump(dict(spec=spec, corner=CORNER, order=int(N), w=w.tolist(), v=v.tolist(), z=z.tolist()),
              open(out.replace('.packed', '.cert.json'), 'w'))
    print('built order', N, '->', out)

if __name__ == '__main__':
    main()
