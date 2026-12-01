"""Multigroup GS (Lemma A / GSCheck.checkGSN, modulus 256) with orbit-structured words.
For each candidate cyclic group Z_m, enumerate quadruples of multiplier-orbit words whose combined
PAF is = 4m-4L (mod 256) at all nonzero shifts (premise P1), keeping their row-sum vectors.
Then combine group types (copies share words) so that P2 and P3 hold.  Final hits are checked
directly by an independent re-implementation of checkGSN (P1-P3 on explicit words)."""
import numpy as np, sys, json, math, itertools as it, sympy as sp
from search import Group, setup, paf_vectors, word_from_mask
from orbits import gen_subgroup, orbit_cats
M = 256

def orbit_spaces(m, maxc):
    if m == 1: return [np.zeros(1, dtype=np.int64)]
    if m <= 10: return [np.arange(m, dtype=np.int64)]  # every word (each point its own class)
    U = [u for u in range(1, m) if math.gcd(u, m) == 1]; seen = set(); out = []
    for g in U:
        H = gen_subgroup(m, [g])
        if H in seen: continue
        seen.add(H); cat = orbit_cats(m, H); c = int(cat.max()) + 1
        if c <= maxc: out.append(cat)
    return out

def _sub(lst, k=6):
    # representatives with distinct |row sum| are what matter; keep a few
    return lst[:: max(1, len(lst) // k)][:k]

def quads(m, T, maxc=11, maxpairs=4_000_000, cap=20000):
    """return list of (rowsum tuple, words) for quadruples with combined PAF = T mod 256"""
    res = {}
    for cat in orbit_spaces(m, maxc):
        c = int(cat.max()) + 1
        masks = np.arange(1 << c, dtype=np.int64)
        if m == 1:
            for mm in it.product(range(2), repeat=4):
                ws = [np.array([1 - 2 * b]) for b in mm]
                res.setdefault(tuple(int(w.sum()) for w in ws), ws)
            continue
        G = Group([m]); cc, sizes, Nrep, reps = setup(G, cat)
        P = paf_vectors(masks, Nrep, c) % M
        sums = (1 - 2 * ((masks[:, None] >> np.arange(c)[None, :]) & 1)) @ sizes
        # group by PAF vector
        key = {}
        for i in range(len(masks)): key.setdefault(P[i].tobytes(), []).append(i)
        ks = list(key); KP = np.array([np.frombuffer(k, dtype=np.int64) for k in ks])
        L = len(ks)
        if L * (L + 1) // 2 > maxpairs: continue
        pair = {}
        for x in range(L):
            S = (KP[x][None, :] + KP[x:]) % M
            for y in range(S.shape[0]):
                pair.setdefault(S[y].tobytes(), []).append((x, x + y))
        Tv = np.full(KP.shape[1], T % M)
        for k, lst in pair.items():
            z = ((Tv - np.frombuffer(k, dtype=np.int64)) % M).tobytes()
            if z not in pair: continue
            for (x, y) in lst[:6]:
                for (u, v) in pair[z][:6]:
                    for combo in it.product(*[_sub(key[ks[z_]]) for z_ in (x, y, u, v)]):
                        rs = tuple(sorted(abs(int(sums[i])) for i in combo))
                        if rs not in res:
                            res[rs] = [word_from_mask(cat, int(masks[i])) for i in combo]
                        if len(res) >= cap: return res
    return res

def check(L, groups):
    """groups: list of lists of 4 numpy words; independent checkGSN(256, 4L)"""
    assert sum(len(g[0]) for g in groups) == L
    for ws in groups:
        m = len(ws[0])
        for t in range(1, m):
            C = sum(int(w @ np.roll(w, -t)) for w in ws)
            if (C - (4 * m - 4 * L)) % M: return False
    rs = [[int(w.sum()) for w in ws] for ws in groups]; ms = [len(g[0]) for g in groups]
    for a in range(len(groups)):
        for b in range(len(groups)):
            if a == b: continue
            for i in range(4):
                for j in range(4):
                    if ((rs[a][i] - rs[b][i]) - (rs[a][j] - rs[b][j])) % M: return False
            if (sum(rs[a][i] + rs[b][i] for i in range(4)) + 4 * (L - ms[a] - ms[b])) % M: return False
    return True

def signed_orders(absr):
    """all signed/permuted versions of an |r| multiset"""
    out = set()
    for p in set(it.permutations(absr)):
        for sg in it.product((1, -1), repeat=4):
            out.add(tuple(s * x for s, x in zip(sg, p)))
    return out

def align(ws, absr, target):
    """negate/permute words ws (whose |rowsums| sorted = absr) to have row sums == target"""
    rs = [int(w.sum()) for w in ws]
    for p in it.permutations(range(4)):
        out = []
        for i, j in enumerate(p):
            if rs[j] == target[i]: out.append(ws[j])
            elif rs[j] == -target[i]: out.append(-ws[j])
            else: break
        if len(out) == 4: return out
    return None
