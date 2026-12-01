"""Build the order-716 witness from bord_k22.json exactly as Lean's Hadamard256.bordered:
H = [[K0, E4 Uᵀ], [U F4, patch4 w]], patch4 = gsArray(circ w0..w3, R), G = Z_2 x Z_89
(index x1*89+x2), circ(v)[x,y] = v(x-y), R[x,y] = [y = -x].
Writes ../../wit/716.packed (LSB-first, bit 1 = -1) and ../../wit/716.cert.json."""
import json, hashlib, numpy as np
from pathlib import Path
HERE = Path(__file__).resolve().parent
WIT = HERE.parent.parent / 'wit'
d = json.load(open(HERE / 'bord_k22.json'))
t, s = d['t'], d['s']; m = t * s
els = [(a, b) for a in range(t) for b in range(s)]
ix = {e: i for i, e in enumerate(els)}
sub = lambda x, y: ((x[0] - y[0]) % t, (x[1] - y[1]) % s)
neg = lambda x: ((-x[0]) % t, (-x[1]) % s)
w = [np.array([1 if c == '+' else -1 for c in W], dtype=np.int64) for W in d['words']]
D = np.array([[ix[sub(x, y)] for y in els] for x in els])
C = [wi[D] for wi in w]
R = np.zeros((m, m), dtype=np.int64)
for x in els: R[ix[x], ix[neg(x)]] = 1
a, b, c, dd = C
blocks = [[a, -(b @ R), -(c @ R), -(dd @ R)],
          [b @ R, a, -(dd.T @ R), c.T @ R],
          [c @ R, dd.T @ R, a, -(b.T @ R)],
          [dd @ R, -(c.T @ R), b.T @ R, a]]
P = np.block(blocks)
K0 = np.array([[1, -1, -1, -1], [-1, 1, -1, -1], [-1, -1, 1, -1], [-1, -1, -1, 1]])
F4 = np.array([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]])
E4 = np.array([[1, -1, -1, -1], [1, 1, -1, 1], [1, -1, 1, 1], [1, 1, 1, -1]])
U = np.kron(np.eye(4, dtype=np.int64), np.ones((m, 1), dtype=np.int64))
H = np.block([[K0, E4 @ U.T], [U @ F4, P]])
n = H.shape[0]; assert n == 716 and set(np.unique(H)) == {-1, 1}
for G in (H @ H.T, H.T @ H):
    E = G - n * np.eye(n, dtype=np.int64)
    assert np.all(E % 256 == 0)
g = np.gcd.reduce((H @ H.T - n * np.eye(n, dtype=np.int64)).ravel())
print('rows gcd', g, 'exact Hadamard:', bool(np.all(H @ H.T == n * np.eye(n, dtype=np.int64))))
nb = (n + 7) // 8
bits = (H == -1).astype(np.uint8)
pad = np.zeros((n, nb * 8), dtype=np.uint8); pad[:, :n] = bits
packed = np.packbits(pad.reshape(n, nb, 8)[:, :, ::-1], axis=2).reshape(n, nb)
WIT.mkdir(exist_ok=True)
out = WIT / '716.packed'
out.write_bytes(packed.tobytes())
sha = hashlib.sha256(out.read_bytes()).hexdigest()
json.dump(dict(order=716, construction='four-row bordered Goethals-Seidel (Hadamard256.bordered), mod-256 relaxed',
               group=[t, s], multiplier_subgroup_order=d['k'], words=d['words'],
               combined_paf_values_nonzero=d['totals'], word_sums=[int(x.sum()) for x in w],
               search='agents/716/bord_orbit.py 22 (exhaustive MITM over orbit assignments; first hit)',
               lean='Hadamard256.Ind.mh716 (Ind/D716.lean, L4Check.checkBord 716 2 89)',
               sha256_packed_rows=sha), open(WIT / '716.cert.json', 'w'), indent=1)
print('wrote', out, sha)
