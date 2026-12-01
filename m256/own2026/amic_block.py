"""Block-structured amicable pair search.  t = m*k, N = I_m (x) H (H a k x k Hadamard, x = k).
M has k x k blocks: diagonal blocks are +-1 Hadamard-type S (|M| = 1 on supp N), off-diagonal blocks
are 2*U with U from an alphabet (k x k Hadamard matrices, weighing matrices with zeros, signed perms).
Per row: y entries of +-2 and y0 zeros.  Conditions: M M^T = (k + 4y) I, M N^T symmetric.
Usage: amic_block.py k m y y0 seed out.json"""
import numpy as np, itertools as it, sys, json, random
k, m, y, y0, seed, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
rng = random.Random(seed); t = m * k; c = k + 4 * y
def mats(k, w):
    """all k x k matrices, entries 0/+-1, w nonzeros per row, orthogonal rows (U U^T = w I), first-row-sign free"""
    rows = [np.array(r) for r in it.product((-1, 0, 1), repeat=k) if sum(1 for v in r if v) == w]
    res = []
    def rec(ch):
        if len(ch) == k: res.append(np.array(ch)); return
        for r in rows:
            if all(r @ q == 0 for q in ch): rec(ch + [r])
    rec([]); return res
Hs = mats(k, k)                     # all k x k Hadamard matrices
H = Hs[0]                           # N block
alph = []
for w in range(1, k + 1):
    for U in mats(k, w):
        if w == k or w >= 1: alph.append((2 * U, int((U == 0).sum(axis=1)[0]), w))
# keep alphabet entries whose zeros per row are constant (they are) ; diag candidates: Hadamard S with S H^T symmetric-compatible later
print('Hadamard', len(Hs), 'alphabet', len(alph), flush=True)
diagc = Hs
N = np.kron(np.eye(m, dtype=int), H)
def rowcands(i, prev):
    """random sample of block rows i consistent with previous block rows"""
    out = []
    others = [j for j in range(m) if j != i]
    tries = 0
    while len(out) < 400 and tries < 200000:
        tries += 1
        blocks = {}
        S = diagc[rng.randrange(len(diagc))]
        blocks[i] = S
        zeros = 0; twos = 0
        for j in others:
            U, z, w = alph[rng.randrange(len(alph))] if rng.random() < 0.97 else (np.zeros((k, k), int), k, 0)
            blocks[j] = U; zeros += z; twos += w
        if zeros != y0 or twos != y: continue
        R = np.hstack([blocks[j] for j in range(m)])
        if not np.array_equal(R @ R.T, c * np.eye(k, dtype=int)): continue
        Ni = N[i * k:(i + 1) * k]
        ok = True
        for (pi, PR) in prev:
            Np = N[pi * k:(pi + 1) * k]
            if np.any(R @ PR.T) or not np.array_equal(R @ Np.T, (Ni @ PR.T)): ok = False; break
        if ok: out.append(R)
    return out
best = 0
for restart in range(100000):
    prev = []
    for i in range(m):
        cs = rowcands(i, prev)
        if not cs: break
        prev.append((i, cs[0]))
    best = max(best, len(prev))
    if len(prev) == m:
        M = np.vstack([r for _, r in prev])
        ok = np.array_equal(M @ M.T, c * np.eye(t, dtype=int)) and np.array_equal(M @ N.T, N @ M.T)
        print('found', ok, flush=True)
        if ok: json.dump(dict(t=t, x=k, y=y, M=M.tolist(), N=N.tolist()), open(out, 'w')); break
    if restart % 50 == 0: print('restart', restart, 'best depth', best, flush=True)
