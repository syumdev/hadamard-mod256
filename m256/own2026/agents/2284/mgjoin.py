"""Join cached per-group P1 tuple sets for Lemma A (checkGSN 256 2284), k = 2 or 3 groups.
Canonical key of a row-sum 4-tuple: translation class kappa of the multiset {r_i mod 256}, offset o.
P2 holds iff the groups share kappa (words then aligned by a common permutation); P3 reduces to
conditions on e_a = o_a - m_a mod 64 (derived in REPORT).  Every hit is rechecked exactly."""
import sys, os, json, itertools, numpy as np
from mg2 import verify, Lt
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from orbits import gen_subgroup, orbit_cats
def canon(R):
    S = np.sort(R % 256, axis=1); best = None
    for j in range(4):
        T = np.sort((S - S[:, j:j+1]) % 256, axis=1)
        k = ((T[:, 1] * 256 + T[:, 2]) * 256 + T[:, 3])
        if best is None: best, off = k, S[:, j].copy()
        else:
            better = k < best; best = np.where(better, k, best); off = np.where(better, S[:, j], off)
    return best, off
def load(m, g):
    z = np.load(f'cache/P1_{m}_{g}.npz', allow_pickle=False); M, R = z['masks'], z['r']
    k, o = canon(R); e = (o - m) % 64
    kap_sum = None
    return dict(m=m, g=g, M=M, R=R, k=k, e=e, cat=orbit_cats(m, gen_subgroup(m, [g])))
def sumk(k):  # sum of canonical multiset representative
    return (k // 65536) + (k // 256) % 256 + k % 256
def align(Ra, Rb):
    """permutation p with Rb[p] - Ra constant mod 256"""
    for p in itertools.permutations(range(4)):
        d = (Rb[list(p)] - Ra) % 256
        if len(set(d.tolist())) == 1: return list(p)
    return None
def finish(groups, idx):
    base = groups[0]['R'][idx[0]]; sol = []
    for G, i in zip(groups, idx):
        p = align(base, G['R'][i]); assert p is not None
        sol.append((G['m'], G['cat'], G['M'][i][p]))
    return verify(sol)
if __name__ == '__main__':
    specs = [tuple(map(int, s.split(':'))) for s in sys.argv[1:]]
    assert sum(m for m, g in specs) == Lt
    groups = [load(m, g) for m, g in specs]
    for G in groups: print(G['m'], G['g'], 'tuples', len(G['M']), 'distinct (kappa,e)', len(set(zip(G['k'].tolist(), G['e'].tolist()))))
    # index each group by kappa -> list of (e, row)
    idx = []
    for G in groups:
        d = {}
        for row, (kk, ee) in enumerate(zip(G['k'].tolist(), G['e'].tolist())): d.setdefault(kk, {}).setdefault(ee, row)
        idx.append(d)
    common = set(idx[0]).intersection(*[set(d) for d in idx[1:]])
    print('common kappa', len(common))
    for kk in common:
        s2 = int(sumk(kk))  # sum of kappa entries (integers 0..255); P3 uses Sigma kappa/2 mod 64
        if s2 % 2: continue
        hk = s2 // 2
        if len(groups) == 2:
            for ea, ra in idx[0][kk].items():
                eb = (-Lt - hk - ea) % 64
                if eb in idx[1][kk]:
                    ok, gw, r = finish(groups, [ra, idx[1][kk][eb]]); print('HIT', ok, r)
                    if ok: json.dump(dict(n=2284, groups=[dict(m=len(ws[0]), words=[''.join('+' if v > 0 else '-' for v in w) for w in ws]) for ws in gw], row_sums=r, spec=specs), open('mg_hit.json', 'w'), indent=1); sys.exit()
        else:
            for ea, ra in idx[0][kk].items():
                if (2 * ea + Lt + hk) % 64: continue
                rows = [ra]
                for d in idx[1:]:
                    if ea in d[kk]: rows.append(d[kk][ea])
                if len(rows) == len(groups):
                    ok, gw, r = finish(groups, rows); print('HIT', ok, r)
                    if ok: json.dump(dict(n=2284, groups=[dict(m=len(ws[0]), words=[''.join('+' if v > 0 else '-' for v in w) for w in ws]) for ws in gw], row_sums=r, spec=specs), open('mg_hit.json', 'w'), indent=1); sys.exit()
    print('no hit')
