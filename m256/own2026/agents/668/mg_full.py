"""Uncapped stage 1 for multigroup GS (checkGSN 256 668).
Lemma (proved in REPORT): a group of size m with 2 <= m <= 37 cannot satisfy P1, so only m = 1 or m >= 38.
For each m in [38,166] and each multiplier subgroup with CMIN <= #orbits <= CMAX: all P1 solutions
(4 orbit words) are found by MITM, and the COMPLETE set of abs-row-sum 4-tuples is collected
(pairs are deduplicated on (PAF-key, |r_i|, |r_j|) before joining, so nothing is truncated)."""
import sys, json, itertools as it
import numpy as np
from mg_exh_lib import subgroups, orbits
L = 167; M = 256; CMIN = int(sys.argv[1]); CMAX = int(sys.argv[2])
out = open(f"full_c{CMIN}_{CMAX}.jsonl", "w")
for m in range(38, L):
    target = (4 * m - 4 * L) % M
    done = set()
    for H in sorted(subgroups(m), key=len):
        orbs = orbits(m, H); c = len(orbs)
        if not (CMIN <= c <= CMAX): continue
        key0 = tuple(map(tuple, orbs))
        if key0 in done: continue
        done.add(key0)
        B = np.zeros((c, m), np.int64)
        for j, o in enumerate(orbs): B[j, o] = 1
        S = np.array(list(it.product([1, -1], repeat=c - 1)), np.int8)
        S = np.hstack([np.ones((len(S), 1), np.int8), S]).astype(np.int64)
        W = S @ B
        cls = []; seen = set()
        for o in orbs:
            if o[0] == 0 or o[0] in seen: continue
            seen |= set(o); seen |= {(-x) % m for x in o}; cls.append(o[0])
        P = np.stack([(W * np.roll(W, -u, axis=1)).sum(1) for u in cls], 1) % M
        rs = np.abs(W.sum(1)).astype(np.uint8); n = len(W); R = len(cls)
        # dedupe single words on (P, rs) first
        WP = np.hstack([P.astype(np.uint8), rs[:, None]])
        WP = np.unique(WP, axis=0); P1 = WP[:, :R].astype(np.int64); r1 = WP[:, R]
        nn = len(WP)
        I, J = np.triu_indices(nn)
        K = ((P1[I] + P1[J]) % M).astype(np.uint8)
        ra = np.minimum(r1[I], r1[J]); rb = np.maximum(r1[I], r1[J])
        rows = np.unique(np.hstack([K, ra[:, None], rb[:, None]]), axis=0)
        del I, J, K
        keys = rows[:, :R]; rr = rows[:, R:]
        dt = np.dtype((np.void, R))
        kv = np.ascontiguousarray(keys).view(dt).ravel()
        comp = np.ascontiguousarray(((target - keys.astype(np.int64)) % M).astype(np.uint8)).view(dt).ravel()
        lo = np.searchsorted(kv, comp, 'left'); hi = np.searchsorted(kv, comp, 'right')
        tuples = set()
        for h in np.where(hi > lo)[0]:
            a = tuple(int(x) for x in rr[h])
            for q in range(lo[h], hi[h]):
                tuples.add(tuple(sorted(a + tuple(int(x) for x in rr[q]))))
        rec = dict(m=m, H=sorted(H), c=c, classes=R, words=n, distinct=int(nn), tuples=sorted(tuples))
        out.write(json.dumps(rec) + "\n"); out.flush()
        print(m, len(H), c, R, n, nn, len(tuples), flush=True)
