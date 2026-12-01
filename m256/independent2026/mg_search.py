"""Multigroup GS (Lemma A, lean GSCheck.checkGSN) with constant-PAF character words.
Group a = Z_m (m prime or 1); its four words are taken from
  J (all +1), J-2d (one -1 at 0), Legendre l_e = chi + e*delta (m prime), and negations.
PAFs at nonzero shifts are constant except the Legendre words for m = 1 mod 4, which are only
used as a pair {l_+, l_-} (combined PAF -2).  Search for groups with sum m_a = L and premises
P1-P3 modulo 256.  Every hit is re-verified on the explicit words (direct PAF over all shifts)."""
import itertools as it, sys, sympy as sp, numpy as np, json
M = 256

def basic(m):
    """list of (name, rowsum, paf_const or None (pairable), kind)"""
    out = []
    for s in (1, -1):
        out.append((('J', s), s * m, m))
        if m >= 2: out.append((('Jd', s), s * (m - 2), m - 4))
    if m >= 3 and sp.isprime(m):
        for e in (1, -1):
            for s in (1, -1):
                out.append((('L', e, s), s * e, -1 if m % 4 == 3 else None))
    return out

def configs(m, L):
    """all multisets of 4 basic words with combined PAF = 4m-4L mod 256"""
    B = basic(m); res = []
    target = (4 * m - 4 * L) % M
    for combo in it.combinations_with_replacement(range(len(B)), 4):
        ws = [B[i] for i in combo]
        if m == 1:
            res.append(ws); continue
        consts = [w[2] for w in ws if w[2] is not None]
        nones = [w for w in ws if w[2] is None]
        if nones:  # m = 1 mod 4 Legendre: need an equal number of e=+1 and e=-1
            ep = sum(1 for w in nones if w[0][1] == 1); en = len(nones) - ep
            if ep != en: continue
            C = sum(consts) - 2 * ep
        else:
            C = sum(consts)
        if C % M == target: res.append(ws)
    return res

def word(m, name):
    if name[0] == 'J': return name[1] * np.ones(m, dtype=np.int64)
    if name[0] == 'Jd':
        w = np.ones(m, dtype=np.int64); w[0] = -1; return name[1] * w
    _, e, s = name
    chi = np.array([0] + [1 if pow(x, (m - 1) // 2, m) == 1 else -1 for x in range(1, m)], dtype=np.int64)
    chi[0] = e; return s * chi

def check(L, groups):
    """groups: list of (m, [names x4]) ; checks P1-P3 exactly as GSCheck.checkGSN at M=256"""
    W = [[word(m, nm) for nm in names] for m, names in groups]
    tot = sum(m for m, _ in groups); assert tot == L
    for (m, _), ws in zip(groups, W):
        for t in range(1, m):
            C = sum(int(w @ np.roll(w, -t)) for w in ws)
            if (C - (4 * m - 4 * L)) % M: return False, 'P1'
    rs = [[int(w.sum()) for w in ws] for ws in W]
    g = len(groups)
    for a in range(g):
        for b in range(g):
            if a == b: continue
            for i in range(4):
                for j in range(4):
                    if ((rs[a][i] - rs[b][i]) - (rs[a][j] - rs[b][j])) % M: return False, 'P2'
            if (sum(rs[a][i] + rs[b][i] for i in range(4)) + 4 * (L - groups[a][0] - groups[b][0])) % M:
                return False, 'P3'
    return True, rs

def search(L, maxg=4, sizes=None):
    sizes = sizes or [m for m in range(1, L + 1) if m == 1 or sp.isprime(m)]
    C = {m: configs(m, L) for m in sizes}
    C = {m: v for m, v in C.items() if v}
    print('L', L, 'usable sizes', {m: len(v) for m, v in C.items()}, flush=True)
    # each config -> set of ordered row-sum vectors (perms)
    def vecs(ws):
        out = {}
        for p in set(it.permutations(range(4))):
            out.setdefault(tuple(ws[i][1] for i in p), [ws[i][0] for i in p])
        return out
    V = {m: [vecs(ws) for ws in v] for m, v in C.items()}
    ms = sorted(C)
    sols = []
    def rec(rem, start, chosen):
        if rem == 0 and len(chosen) >= 1:
            # chosen: list of (m, cfgidx); try aligning permutations
            first_m, first_c = chosen[0]
            for r0, n0 in V[first_m][first_c].items():
                groups = [(first_m, n0)]; ok = True
                for m, ci in chosen[1:]:
                    found = None
                    for r, nm in V[m][ci].items():
                        d = [(r[i] - r0[i]) % M for i in range(4)]
                        if len(set(d)) == 1: found = nm; break
                    if found is None: ok = False; break
                    groups.append((m, found))
                if ok:
                    good, info = check(L, groups)
                    if good: sols.append(groups); return True
            return False
        if len(chosen) >= maxg: return False
        for k in range(start, len(ms)):
            m = ms[k]
            if m > rem: break
            for ci in range(len(C[m])):
                if rec(rem - m, k, chosen + [(m, ci)]): return True
        return False
    rec(L, 0, [])
    return sols

if __name__ == '__main__':
    for n in [int(x) for x in sys.argv[1].split(',')]:
        L = n // 4
        sols = search(L, maxg=int(sys.argv[2]) if len(sys.argv) > 2 else 3)
        print(n, 'SOLUTION' if sols else 'none', sols[:1], flush=True)
