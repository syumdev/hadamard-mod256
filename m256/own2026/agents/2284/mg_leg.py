"""Planner: multigroup GS (Lemma A / checkGSN) for L=571 with groups Z_q (q prime = 3 mod 4,
words of type Legendre(+/-chi with free value at 0), 'constant', 'constant with flipped 0')
and trivial groups Z_1.  Exact enumeration of type/sign choices; P1,P2,P3 mod 256."""
import itertools, sympy as sp, sys
L = 571; M = 256
def opts(q):
    if q == 1: return [(None, 1), (None, -1)]
    # (paf at u!=0, r)
    return [(-1, 1), (-1, -1), (q - 4, q - 2), (q - 4, -(q - 2)), (q, q), (q, -q)]
def check(parts):
    # for each group choose 4 words; P1 per group; collect r vectors
    per = []
    for q in parts:
        good = []
        for ws in itertools.product(opts(q), repeat=4):
            if q > 1:
                c = sum(w[0] for w in ws)
                if (c - 4 * (q - L)) % M: continue
            good.append(tuple(w[1] for w in ws))
        if not good: return None
        per.append(good)
    # P2: r_a - r_b const vector; normalize r vector by subtracting r[0]
    def key(r): return tuple((x - r[0]) % M for x in r)
    from collections import defaultdict
    # combine
    idx = [defaultdict(list) for _ in parts]
    for a, g in enumerate(per):
        for r in g: idx[a][key(r)].append(r)
    common = set(idx[0])
    for d in idx[1:]: common &= set(d)
    for k in common:
        for combo in itertools.product(*[idx[a][k] for a in range(len(parts))]):
            ok = True
            for a in range(len(parts)):
                for b in range(a + 1, len(parts)):
                    if (sum(combo[a]) + sum(combo[b]) + 4 * (L - parts[a] - parts[b])) % M: ok = False; break
                if not ok: break
            if ok: return combo
    return None
P = [q for q in range(3, L + 1) if sp.isprime(q) and q % 4 == 3]
found = 0
for k in (1, 2, 3):
    for qs in itertools.combinations_with_replacement(P, k):
        rest = L - sum(qs)
        if rest < 0 or rest > 6: continue
        parts = list(qs) + [1] * rest
        r = check(parts)
        if r: print(parts, r, flush=True); found += 1
print('found', found)
