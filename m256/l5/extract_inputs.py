#!/usr/bin/env python3
"""Extract compact certificates for the exact Hadamard inputs of the Miyamoto orders.

For each input order we decode the published math74 PNG (decoder from ../classical/construct.py),
check the matrix is exactly Hadamard, then read four words from its block structure:
  * plain GS / Williamson layout (n = 4m): row 0 of each block in the first block row
    (circulant or back-circulant; either way the periodic autocorrelation of the word equals that
    of the block's generator). Accepted only if sum of PAFs = 4m at 0 and 0 elsewhere.
  * bordered layout (n = 4m + 4): the same from the lower-right 4m x 4m part. Accepted only if the
    PAF sum is -4 at every nonzero shift and the word sums are (+-2, 0, 0, 0); words are reordered
    and negated so the sums are exactly (2, 0, 0, 0).
The layout is NOT trusted: only the word conditions matter, and Lean re-checks them.
"""
import json, sys, hashlib
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from decode import dense  # noqa
HERE = Path(__file__).resolve().parent
CACHE = HERE.parents[0] / 'classical' / 'png_cache'

def png_path(n):
    p = HERE / 'png' / f'Hadamard_{n:04d}.png'
    return p if p.exists() else CACHE / f'Hadamard_{n:04d}.png'

def kind(B):
    m = len(B); i = np.arange(m)
    if np.array_equal(B, B[0][(i[None, :] - i[:, None]) % m]): return 'circ'
    if np.array_equal(B, B[0][(i[None, :] + i[:, None]) % m]): return 'back'
    return None

def paf(w):
    m = len(w)
    return np.array([int(np.dot(w, np.roll(w, -s))) for s in range(m)])

def words_from(H, off, m):
    ws = []
    for J in range(4):
        B = H[off:off + m, off + J * m: off + (J + 1) * m]
        if kind(B) is None: return None
        ws.append(B[0].copy())
    return ws

def s(w): return ''.join('+' if v == 1 else '-' for v in w)

out = {}
for n in map(int, sys.argv[1:]):
    p = png_path(n)
    H = dense(n, p)
    rec = {'order': n, 'png': p.name, 'png_sha256': hashlib.sha256(p.read_bytes()).hexdigest()}
    if not np.array_equal(H @ H.T, n * np.eye(n, dtype=np.int64)):
        rec['status'] = 'FAIL: decoded matrix not exact'; out[n] = rec; continue
    m = n // 4
    ws = words_from(H, 0, m)
    if ws is not None:
        tot = sum(paf(w) for w in ws)
        if tot[0] == 4 * m and np.all(tot[1:] == 0):
            rec.update(kind='gs', m=m, words=[s(w) for w in ws], status='OK'); out[n] = rec; continue
    m = (n - 4) // 4
    ws = words_from(H, 4, m) if (n - 4) % 4 == 0 else None
    if ws is not None:
        tot = sum(paf(w) for w in ws); sums = [int(w.sum()) for w in ws]
        nz = [i for i, x in enumerate(sums) if x != 0]
        if np.all(tot[1:] == -4) and len(nz) == 1 and abs(sums[nz[0]]) == 2:
            k = nz[0]; w0 = ws[k] * (1 if sums[k] == 2 else -1)
            rest = [ws[i] for i in range(4) if i != k]
            ws = [w0] + rest
            if [int(w.sum()) for w in ws] == [2, 0, 0, 0]:
                rec.update(kind='bordered', m=m, words=[s(w) for w in ws], status='OK'); out[n] = rec; continue
    rec['status'] = 'FAIL: no GS or bordered word structure found'
    out[n] = rec
for n, r in out.items(): print(n, r['status'], r.get('kind'), r.get('m'))
prev = {}
f = HERE / 'input_words.json'
if f.exists(): prev = json.loads(f.read_text())
prev.update({str(k): v for k, v in out.items()})
f.write_text(json.dumps(prev, indent=1))
