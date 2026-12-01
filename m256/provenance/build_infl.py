"""Build the explicit mod-256 matrix of a rank-2/4 inflation (the matrix of Lean's rank2_step /
rank4_step / rank4_of_hadamard) and write it as packed rows for mhcheck.

seed: exact Paley I/II matrix of order s (q prime), normalized by row/column signs and
permutations so that its top-left t x t block is A2 = [[1,-1],[1,1]] or cornerA4.
patch K: rank 2: [[W0, -W1 R], [W1 R, W0]];  rank 4: the GS array gsBlocks(W0..W3, R) of Lean,
with W(x, y) = w(x - y) and (W R)(x, y) = w(x + y) on G = Z_a x Z_b.
X = [[K, rep B], [C rep^T, D]],  N = s + t (|G| - 1).
Nothing here is evidence: the written matrix is judged by mhcheck only."""
import hashlib, json, sys
import numpy as np
from sympy import isprime

A2 = np.array([[1, -1], [1, 1]])
A4 = np.array([[1, -1, -1, -1], [1, 1, -1, 1], [1, 1, 1, -1], [1, -1, 1, 1]])

def chi_table(q):
    c = -np.ones(q, dtype=np.int8); c[0] = 0
    c[(np.arange(1, q) ** 2) % q] = 1
    return c

def paley(kind, q):
    assert isprime(q)
    chi = chi_table(q)
    idx = (np.arange(q)[:, None] - np.arange(q)[None, :]) % q
    Q = chi[idx].astype(np.int8)                   # Q[x, y] = chi(x - y)
    if kind == 'I':
        assert q % 4 == 3
        S = np.zeros((q + 1, q + 1), dtype=np.int8)
        S[0, 1:] = 1; S[1:, 0] = -1; S[1:, 1:] = Q
        H = S + np.eye(q + 1, dtype=np.int8)
    else:
        assert q % 4 == 1
        C = np.zeros((q + 1, q + 1), dtype=np.int8)
        C[0, 1:] = 1; C[1:, 0] = 1; C[1:, 1:] = Q
        I = np.eye(q + 1, dtype=np.int8)
        H = np.block([[C + I, C - I], [C - I, -C - I]]).astype(np.int8)
    return H

def normalize_corner(H, t):
    target = A2 if t == 2 else A4
    H = H.copy()
    H = H * H[0][None, :]                          # row 0 all +1 (column signs)
    for flip in (1, -1):
        Hf = H.copy()
        if t == 4: Hf[3] *= flip
        need = [target[1:, j] * target[0, j] for j in range(t)]   # column patterns after making row0 = +
        cols = []
        for pat in need:
            m = np.all(Hf[1:t, :] == pat[:, None], axis=0)
            m[cols] = False
            cand = np.nonzero(m)[0]
            if len(cand) == 0: break
            cols.append(int(cand[0]))
        if len(cols) == t:
            rest = [j for j in range(H.shape[1]) if j not in set(cols)]
            Hp = Hf[:, cols + rest]
            for j in range(t):
                if target[0, j] == -1: Hp[:, j] *= -1
            assert np.array_equal(Hp[:t, :t], target)
            return Hp
    raise ValueError('no corner')

def patch(words, a, b, t):
    p = a * b
    W = [np.array([1 if c == '+' else -1 for c in w], dtype=np.int8) for w in words]
    x1 = np.arange(p) // b; x2 = np.arange(p) % b
    dif = ((x1[:, None] - x1[None, :]) % a) * b + (x2[:, None] - x2[None, :]) % b
    sm = ((x1[:, None] + x1[None, :]) % a) * b + (x2[:, None] + x2[None, :]) % b
    circ = [w[dif] for w in W]; circR = [w[sm] for w in W]
    circT = [w[dif.T] for w in W]; circTR = [w[(((x1[None, :] - x1[:, None]) % a) * b
                                                 + (x2[None, :] - x2[:, None]) % b).T] for w in W]
    # (W^T R)(x, y) = W^T(x, -y) = W(-y, x) = w(-y - x)
    neg = ((-x1[:, None] - x1[None, :]) % a) * b + (-x2[:, None] - x2[None, :]) % b
    circTR = [w[neg] for w in W]
    if t == 2:
        a0, b0 = circ[0], circR[1]
        return np.block([[a0, -b0], [b0, a0]]).astype(np.int8)
    A, Bm, C, D = circ
    BR, CR, DR = circR[1], circR[2], circR[3]
    BtR, CtR, DtR = circTR[1], circTR[2], circTR[3]
    return np.block([[A, -BR, -CR, -DR],
                     [BR, A, -DtR, CtR],
                     [CR, DtR, A, -BtR],
                     [DR, -CtR, BtR, A]]).astype(np.int8)

def inflate(K, H, t, p):
    s = H.shape[0]; N = s + t * (p - 1)
    B = H[:t, t:]; C = H[t:, :t]; D = H[t:, t:]
    rep = np.zeros((t * p, t), dtype=np.int8)
    for i in range(t): rep[i * p:(i + 1) * p, i] = 1
    X = np.empty((N, N), dtype=np.int8)
    X[:t * p, :t * p] = K
    X[:t * p, t * p:] = np.repeat(B, p, axis=0)          # rep @ B
    X[t * p:, :t * p] = np.repeat(C, p, axis=1)          # C @ rep^T
    X[t * p:, t * p:] = D
    return X

def write_packed(X, path):
    h = hashlib.sha256()
    with open(path, 'wb') as f:
        for i in range(0, X.shape[0], 2048):
            blk = np.packbits(X[i:i + 2048] < 0, axis=1, bitorder='little')
            f.write(blk.tobytes()); h.update(blk.tobytes())
    return h.hexdigest()

def build(spec, out):
    H = paley(spec['seed_type'], spec['q'])
    assert H.shape[0] == spec['s']
    G = H.astype(np.float32)        # float32 BLAS is exact here (|entries| <= s < 2^24)
    assert np.array_equal(G @ G.T, spec['s'] * np.eye(spec['s'], dtype=np.float32)), 'seed not exact'
    Hn = normalize_corner(H, spec['t'])
    K = patch(spec['words'], spec['a'], spec['b'], spec['t'])
    X = inflate(K, Hn, spec['t'], spec['a'] * spec['b'])
    assert X.shape[0] == spec['order'] and np.all(np.abs(X) == 1)
    return write_packed(X, out)

if __name__ == '__main__':
    spec = json.load(open(sys.argv[1]))
    print(build(spec, sys.argv[2]))
