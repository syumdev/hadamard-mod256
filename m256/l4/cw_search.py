"""G(T(t),WT(w)) orders with circulant Williamson-type ingredients: recover the four length-w
circulant patterns from the math74 PNG blocks, combine them with T-sequences of length t in the
Cooper-Wallis form, and keep any combination whose four words on Z_t x Z_w have zero combined
periodic autocorrelation (exact integer check). Provenance of the words is irrelevant: the
certificate is the PAF identity, re-checked in Lean."""
import json, sys, itertools, numpy as np
from pathlib import Path
sys.path.insert(0, '../classical')
from gs_extract import dense_from_png
from bh_probe import classify
def paf2(words, t, w):
    tot = np.zeros((t, w), dtype=np.int64)
    for X in words:
        F = np.fft.fft2(X.astype(float)); tot += np.rint(np.fft.ifft2(F*np.conj(F)).real).astype(np.int64)
    return tot
def patterns(n, w):
    H = dense_from_png(n).astype(np.int64); g = n // w; P = []
    for p in range(g):
        for q in range(g):
            X = H[p*w:(p+1)*w, q*w:(q+1)*w]; k = classify(X)
            r = X[0] if k == 'C' else X[0][::-1]  # back-circulant: X = C R -> first row reversed is circulant row (up to shift)
            if k == 'B':
                i = np.arange(w)
                # find circulant c with X = circ(c) R, R: j -> w-1-j
                r = X[:, ::-1][0]
            key = r if r[0] > 0 else -r
            if not any(np.array_equal(key, z) for z in P): P.append(key)
    return P
for n, t, w in [(5588, 11, 127), (8636, 17, 127), (9652, 19, 127), (6580, 47, 35)]:
    P = patterns(n, w)
    T = np.array(json.load(open(f'../classical/ingredients/T{t}.json'))['rows'])
    print(n, 'patterns', len(P), 'T support sizes', [int(np.abs(x).sum()) for x in T]); sys.stdout.flush()
    found = None
    S = [[1,1,1,1],[-1,1,-1,1],[-1,1,1,-1],[-1,-1,1,1]]
    PERM = [[0,1,2,3],[1,0,3,2],[2,3,0,1],[3,2,1,0]]
    for roles in itertools.permutations(range(len(P)), 4):
        for revs in itertools.product([0, 1], repeat=4):
            base = [P[roles[k]] if not revs[k] else np.roll(P[roles[k]][::-1], 1) for k in range(4)]
            words = []
            for i in range(4):
                X = np.zeros((t, w), dtype=np.int64)
                for j in range(4):
                    X += S[i][j] * np.outer(T[j], base[PERM[i][j]])
                words.append(X)
            if not all(np.all(np.abs(X) == 1) for X in words): continue
            c = paf2(words, t, w); c[0, 0] -= 4*t*w
            if not c.any():
                found = words; break
        if found: break
    print(n, 'FOUND' if found else 'not found'); sys.stdout.flush()
    if found:
        json.dump({"order": n, "group": [t, w], "kind": "abel",
                   "source": f"Cooper-Wallis form from T({t}) (Sage T_sequences_smallcases) and the four circulant patterns of the math74 PNG",
                   "words": ["".join('+' if v > 0 else '-' for v in X.ravel()) for X in found],
                   "paf_check": "combined 2-D PAF = 4tw at 0, 0 elsewhere (cw_search.py)"}, open(f'words/{n}.json', 'w'), indent=1)
