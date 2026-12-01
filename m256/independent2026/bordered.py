"""Two-group GS (Lemma A, checkGSN at M=256) with groups Z_1 and Z_{L-1}  ("bordered" shape).
Premises reduce to: four words a_i on Z_{L-1} with combined PAF = -4 (mod 256) at every
nonzero shift, row sums a_i = eps_i + d where eps_i = +-1 are the Z_1 words, sum(eps) = +-2 and
d = -sum(eps)/2 (mod 64).  Words are unions of multiplier orbits of Z_{L-1}."""
import numpy as np, sys, json, itertools as it, math, time
from search import Group, setup, paf_vectors, word_from_mask
from orbits import gen_subgroup, orbit_cats
from mg_cyc import check
M = 256

def rowsum_patterns():
    pats = []
    for eps in set(it.permutations((1, 1, 1, -1))) | set(it.permutations((-1, -1, -1, 1))):
        S = sum(eps)
        for j in range(4):
            d = (-S // 2 + 64 * j) % M
            pats.append((eps, tuple((e + d) % M for e in eps)))
    return pats

def search(L, H_gens, maxpairs=60_000_000, verbose=True):
    m = L - 1; G = Group([m])
    H = gen_subgroup(m, H_gens); cat = orbit_cats(m, H)
    c, sizes, Nrep, reps = setup(G, cat)
    masks = np.arange(1 << c, dtype=np.int64)
    P = paf_vectors(masks, Nrep, c) % M
    rs = ((1 - 2 * ((masks[:, None] >> np.arange(c)[None, :]) & 1)) @ sizes) % M
    if verbose: print(f'L={L} m={m} |H|={len(H)} cats={c} shift classes={len(reps)}', flush=True)
    T = np.full(P.shape[1], (-4) % M)
    # index words by (row sum mod 256)
    byr = {}
    for i in range(len(masks)): byr.setdefault(int(rs[i]), []).append(i)
    pats = rowsum_patterns()
    tried = set()
    for eps, r in pats:
        key = tuple(sorted(r))
        if key in tried: continue
        tried.add(key)
        r = sorted(r)
        lists = [np.array(byr.get(x, []), dtype=np.int64) for x in r]
        if any(len(l) == 0 for l in lists): continue
        # pair table for lists 0,1 and lists 2,3
        A, B, C_, D = lists
        n1 = len(A) * len(B); n2 = len(C_) * len(D)
        if n1 > maxpairs or n2 > maxpairs:
            if verbose: print('skip', r, n1, n2); continue
        S1 = (P[A][:, None, :] + P[B][None, :, :]) % M
        S1 = S1.reshape(-1, P.shape[1])
        k1 = np.zeros(len(S1), dtype=np.int64)
        for j in range(P.shape[1]): k1 = k1 * M + S1[:, j]
        S2 = (T[None, None, :] - P[C_][:, None, :] - P[D][None, :, :]) % M
        S2 = S2.reshape(-1, P.shape[1])
        k2 = np.zeros(len(S2), dtype=np.int64)
        for j in range(P.shape[1]): k2 = k2 * M + S2[:, j]
        if P.shape[1] > 7:  # avoid overflow: use bytes keys instead
            k1 = np.array([x.tobytes() for x in S1]); k2 = np.array([x.tobytes() for x in S2])
        common, i1, i2 = np.intersect1d(k1, k2, return_indices=True)
        if verbose: print('rowsums', r, 'pairs', n1, n2, 'hits', len(common), flush=True)
        if len(common):
            x, y = i1[0], i2[0]
            ia, ib = divmod(int(x), len(B)); ic, id_ = divmod(int(y), len(D))
            mk = [int(A[ia]), int(B[ib]), int(C_[ic]), int(D[id_])]
            ws = [word_from_mask(cat, b) for b in mk]
            rr = [int(w.sum()) for w in ws]
            # choose eps consistent: eps_i = r_i - d, find d
            for eps2, r2 in pats:
                if sorted(x % M for x in rr) == sorted(r2):
                    # align order
                    order = []
                    used = set()
                    for t in r2:
                        for k in range(4):
                            if k not in used and rr[k] % M == t: order.append(k); used.add(k); break
                    wsA = [ws[k] for k in order]
                    groups = [[np.array([e]) for e in eps2], wsA]
                    if check(L, groups):
                        return dict(n=4 * L, L=L, groups=[1, m], H=sorted(H), masks=[mk[k] for k in order],
                                    eps=list(eps2), rowsums=[rr[k] for k in order],
                                    words=[[('+' if e > 0 else '-') for e in eps2],
                                           [''.join('+' if v > 0 else '-' for v in w) for w in wsA]])
    return None

if __name__ == '__main__':
    L = int(sys.argv[1]); gens = [int(x) for x in sys.argv[2].split(',')]
    r = search(L, gens)
    print('RESULT', None if r is None else {k: v for k, v in r.items() if k != 'words'})
    if r: json.dump(r, open(f'bordered_{4*L}.json', 'w'), indent=1)
