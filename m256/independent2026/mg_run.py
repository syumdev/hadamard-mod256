import sys, json, numpy as np, itertools as it, time
from mg_cyc import *

def canon(ms):
    best = None
    for b in ms:
        k = tuple(sorted((x - b) % M for x in ms))
        if best is None or k < best: best = k
    return best

def run(L, maxc=11, mmax=None, mmin=1):
    t0 = time.time(); Q = {}
    for m in range(mmin, (mmax or L - 1) + 1):
        Q[m] = quads(m, 4 * m - 4 * L, maxc=maxc)
    print('L', L, 'types with P1 quads:', {m: len(v) for m, v in Q.items() if v}, f'{time.time()-t0:.0f}s', flush=True)
    # signed multisets per (m,g)
    T = {}
    for m, D in Q.items():
        if not D: continue
        for g in range(1, L // m + 1):
            if g * m >= L: continue
            for absr, ws in D.items():
                for s in signed_orders(absr):
                    if tuple(sorted(s)) != s: continue
                    rho = sum(s)
                    if g >= 2 and (2 * rho + 4 * (L - 2 * m)) % M: continue
                    T.setdefault((m, g), {}).setdefault(canon(s), []).append((s, absr))
    print('types', len(T), flush=True)
    keys = sorted(T)
    for (m1, g1), (m2, g2) in it.combinations_with_replacement(keys, 2):
        if g1 * m1 + g2 * m2 != L or m1 == m2: continue
        for ck in set(T[(m1, g1)]) & set(T[(m2, g2)]):
            for s1, a1 in T[(m1, g1)][ck]:
                for s2, a2 in T[(m2, g2)][ck]:
                    # find alignment permutation p with s1[i]-s2[p[i]] const
                    for p in set(it.permutations(range(4))):
                        d = {(s1[i] - s2[p[i]]) % M for i in range(4)}
                        if len(d) != 1: continue
                        t2 = tuple(s2[p[i]] for i in range(4))
                        if (sum(s1) + sum(t2) + 4 * (L - m1 - m2)) % M: continue
                        w1 = align(Q[m1][a1], a1, s1); w2 = align(Q[m2][a2], a2, t2)
                        groups = [w1] * g1 + [w2] * g2
                        if check(L, groups):
                            return dict(L=L, n=4 * L, types=[[m1, g1], [m2, g2]], rowsums=[list(s1), list(t2)],
                                        words=[[''.join('+' if v > 0 else '-' for v in w) for w in w1],
                                               [''.join('+' if v > 0 else '-' for v in w) for w in w2]])
    return None

if __name__ == '__main__':
    L = int(sys.argv[1]); maxc = int(sys.argv[2]) if len(sys.argv) > 2 else 11
    r = run(L, maxc)
    print('RESULT', None if r is None else {k: v for k, v in r.items() if k != 'words'})
    if r: json.dump(r, open(f'mg_{4*L}.json', 'w'), indent=1)
