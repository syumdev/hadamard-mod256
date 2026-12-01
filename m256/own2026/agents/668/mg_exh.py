"""Exhaustive small-orbit multigroup GS search for n=668 (Lean GSCheck.checkGSN 256 668).
Groups Z_{m_a}, sum m_a = 167. Each group's four words are constant on orbits of a multiplier
subgroup H <= (Z/m)^*. P1: combined PAF of group a == 4 m_a - 668 (mod 256) at nonzero shifts.
P2: r_ai - r_bi == const_ab (mod 256). P3: sum_i (r_ai + r_bi) + 4(167 - m_a - m_b) == 0 (mod 256).
Stage 1 (this file): per (m,H) compute the set of achievable row-sum 4-tuples (abs, sorted) of
P1-solutions, exhaustively via meet-in-the-middle. Output: groups.jsonl.  No external data read.
"""
import sys, json, itertools as it, math
import numpy as np
L = 167; M = 256; CMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
def units(m): return [x for x in range(1, m) if math.gcd(x, m) == 1] if m > 1 else [0]
def subgroups(m):
    U = units(m); subs = set()
    for a in U:
        for b in U:
            H = {1 % m}; frontier = [1 % m]
            while frontier:
                y = frontier.pop()
                for g in (a, b):
                    z = (y * g) % m
                    if z not in H: H.add(z); frontier.append(z)
            subs.add(frozenset(H))
    return subs
def orbits(m, H):
    seen = set(); orbs = []
    for x in range(m):
        if x in seen: continue
        o = sorted({(x * h) % m for h in H}); seen |= set(o); orbs.append(o)
    return orbs
out = open(f"groups_c{CMAX}.jsonl", "w")
for m in range(1, L):
    target = (4 * m - 4 * L) % M
    if m == 1:
        out.write(json.dumps(dict(m=1, H=[0], c=1, tuples=[[1, 1, 1, 1]])) + "\n"); continue
    done = set()
    for H in sorted(subgroups(m), key=len):
        orbs = orbits(m, H); c = len(orbs)
        if c > CMAX: continue
        key0 = tuple(map(tuple, orbs))
        if key0 in done: continue
        done.add(key0)
        B = np.zeros((c, m), np.int64)
        for j, o in enumerate(orbs): B[j, o] = 1
        S = np.array(list(it.product([1, -1], repeat=c - 1)), np.int64)
        S = np.hstack([np.ones((len(S), 1), np.int64), S]) if c > 1 else np.ones((1, 1), np.int64)
        W = S @ B
        # shift classes: orbits of nonzero elements merged with negation
        cls = []; seen = set()
        for o in orbs:
            if o[0] == 0 or o[0] in seen: continue
            u = o[0]; seen |= set(o); seen |= {(-x) % m for x in o}; cls.append(u)
        P = np.stack([(W * np.roll(W, -u, axis=1)).sum(1) for u in cls], 1) if cls else np.zeros((len(W), 0), np.int64)
        rs = np.abs(W.sum(1))
        Pm = P % M
        # pair table
        n = len(W)
        pk = {}
        for i in range(n):
            v = (Pm[i][None, :] + Pm[i:]) % M
            for j, row in zip(range(i, n), v):
                pk.setdefault(row.astype(np.uint8).tobytes(), set()).add((int(rs[i]), int(rs[j])))
        tgt = np.full(len(cls), target, np.int64)
        tuples = set()
        for k, s1 in pk.items():
            kk = ((tgt - np.frombuffer(k, np.uint8).astype(np.int64)) % M).astype(np.uint8).tobytes()
            s2 = pk.get(kk)
            if s2:
                for a in s1:
                    for b in s2: tuples.add(tuple(sorted(a + b)))
        rec = dict(m=m, H=sorted(H), c=c, classes=len(cls), words=n, tuples=sorted(tuples))
        out.write(json.dumps(rec) + "\n"); out.flush()
        print(m, len(H), c, len(cls), n, len(tuples), flush=True)
