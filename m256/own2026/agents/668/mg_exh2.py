"""Vectorised version of mg_exh.py (same search, exhaustive) for orbit counts CMIN..CMAX."""
import sys, json, itertools as it, math
import numpy as np
from mg_exh_lib import subgroups, orbits
L = 167; M = 256; CMIN = int(sys.argv[1]); CMAX = int(sys.argv[2])
out = open(f"groups_c{CMIN}_{CMAX}.jsonl", "w")
for m in range(2, L):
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
        S = np.array(list(it.product([1, -1], repeat=c - 1)), np.int64)
        S = np.hstack([np.ones((len(S), 1), np.int64), S])
        W = S @ B
        cls = []; seen = set()
        for o in orbs:
            if o[0] == 0 or o[0] in seen: continue
            seen |= set(o); seen |= {(-x) % m for x in o}; cls.append(o[0])
        P = np.stack([(W * np.roll(W, -u, axis=1)).sum(1) for u in cls], 1)
        rs = np.abs(W.sum(1)); n = len(W); R = len(cls)
        I, J = np.triu_indices(n)
        K = ((P[I] + P[J]) % M).astype(np.uint8)
        Kc = ((target - K.astype(np.int64)) % M).astype(np.uint8)
        dt = np.dtype((np.void, R))
        kv = np.ascontiguousarray(K).view(dt).ravel(); kcv = np.ascontiguousarray(Kc).view(dt).ravel()
        order = np.argsort(kv, kind='stable'); ks = kv[order]
        lo = np.searchsorted(ks, kcv, 'left'); hi = np.searchsorted(ks, kcv, 'right')
        hit = np.where(hi > lo)[0]
        tuples = set()
        for h in hit[:200000]:
            a = (int(rs[I[h]]), int(rs[J[h]]))
            for q in order[lo[h]:min(hi[h], lo[h] + 2000)]:
                tuples.add(tuple(sorted(a + (int(rs[I[q]]), int(rs[J[q]])))))
        rec = dict(m=m, H=sorted(H), c=c, classes=R, words=n, tuples=sorted(tuples))
        out.write(json.dumps(rec) + "\n"); out.flush()
        print(m, len(H), c, R, n, len(tuples), flush=True)
