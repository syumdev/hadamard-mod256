"""Assemble the full +-1 matrix of a (multigroup) Goethals-Seidel certificate, write it packed
(LSB first, bit 1 = -1, the mhcheck --packed format) and print its SHA-256.
Layout (Lemma A of the M128/M256 proof): A_i = block matrix, diagonal blocks circ(w_ai)
(circ(w)[x,y] = w(y-x)), off-diagonal blocks all +1; R = blockwise reversal x -> -x;
H = [[A1, A2R, A3R, A4R], [-A2R, A1, A4^T R, -A3^T R], [-A3R, -A4^T R, A1, A2^T R],
     [-A4R, A3^T R, -A2^T R, A1]]."""
import numpy as np, sys, json, hashlib

def parse(s): return np.array([1 if ch == '+' else -1 for ch in s], dtype=np.int8)

def build(groups):
    """groups: list of 4-lists of +- strings"""
    W = [[parse(s) for s in g] for g in groups]
    ms = [len(g[0]) for g in W]; L = sum(ms); off = np.cumsum([0] + ms)
    A = [np.ones((L, L), dtype=np.int8) for _ in range(4)]
    Rp = np.zeros(L, dtype=np.int64)
    for a, m in enumerate(ms):
        x = np.arange(m); o = off[a]
        Rp[o + x] = o + (-x) % m
        for i in range(4):
            A[i][o:o + m, o:o + m] = W[a][i][(x[None, :] - x[:, None]) % m]
    R = lambda M: M[:, Rp]          # (M R)[x, y] = M[x, R(y)]
    A1, A2, A3, A4 = A
    H = np.block([[A1, R(A2), R(A3), R(A4)],
                  [-R(A2), A1, R(A4.T), -R(A3.T)],
                  [-R(A3), -R(A4.T), A1, R(A2.T)],
                  [-R(A4), R(A3.T), -R(A2.T), A1]]).astype(np.int8)
    return H

def write_packed(H, path):
    with open(path, 'wb') as f:
        np.packbits(H < 0, axis=1, bitorder='little').tofile(f)
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()

if __name__ == '__main__':
    rec = json.load(open(sys.argv[1])); out = sys.argv[2]
    groups = rec['groups_words'] if 'groups_words' in rec else [rec['words']]
    H = build(groups); n = H.shape[0]; assert n == rec['n']
    print(n, write_packed(H, out))
