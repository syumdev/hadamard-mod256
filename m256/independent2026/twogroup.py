"""Two-group GS (Lemma A, checkGSN 256) on Z_mA + Z_mB, mA + mB = L.  P1: combined PAF of group a
= 4 m_a - 4 L (mod 256) at nonzero shifts; P2: r_Ai - r_Bi = d for all i; P3: rho_A + rho_B = 0.
Group A solutions are collected first; for each (with all word-sign choices) group B is searched
with its four word lists restricted to the required row sums r_Ai - d."""
import numpy as np, sys, json, itertools as it, time
from search import Group, setup, word_from_mask
from orbits import gen_subgroup, orbit_cats
from fourlist import fourlist_hist
from gs_big import pafs
from mg_cyc import check
M = 256

def space(m, gens, sub, rng):
    G = Group([m]); H = gen_subgroup(m, gens); cat = orbit_cats(m, H)
    c, sizes, Nrep, reps = setup(G, cat)
    masks = np.arange(1 << c, dtype=np.int64) if sub >= (1 << c) else np.unique(rng.integers(0, 1 << c, size=sub))
    P = pafs(c, Nrep, masks).astype(np.int16)
    rs = (1 - 2 * ((masks[:, None] >> np.arange(c)[None, :]) & 1)) @ sizes
    return dict(m=m, H=sorted(H), cat=cat, c=c, masks=masks, P=P, rs=rs, classes=len(reps))

def main(L, mA, gA, mB, gB, subA=1 << 21, subB=1 << 21, triesA=30, wantA=50, triesB=8, seed=1, logf=None):
    log = (lambda s: print(s, file=logf, flush=True)) if logf else print
    assert mA + mB == L
    rng = np.random.default_rng(seed); t0 = time.time()
    A = space(mA, gA, subA, rng); B = space(mB, gB, subB, rng)
    log(f'L={L} A: m={mA} cats={A["c"]} classes={A["classes"]} words={len(A["masks"])}; B: m={mB} cats={B["c"]} classes={B["classes"]} words={len(B["masks"])}')
    TA = np.full(A['P'].shape[1], (4 * mA - 4 * L) % M, dtype=np.int64)
    TB = np.full(B['P'].shape[1], (4 * mB - 4 * L) % M, dtype=np.int64)
    LA = np.arange(len(A['masks']))
    solsA, _ = fourlist_hist(A['P'], [LA] * 4, TA, [0, 1], rng, tries=triesA, log=None, want=wantA)
    if not solsA: log('no A solutions'); return None
    log(f'A solutions: {len(solsA)} {time.time()-t0:.0f}s')
    rsB = B['rs'] % M
    tried = set()
    for sa in solsA:
        rA = [int(A['rs'][i]) for i in sa]
        for sg in it.product((1, -1), repeat=4):
            r = [s * x for s, x in zip(sg, rA)]; rho = sum(r)
            for j in range(4):
                d = (rho // 2 + 64 * j) % M
                need = tuple((x - d) % M for x in r)
                key = tuple(sorted(need))
                if key in tried: continue
                tried.add(key)
                lists = [np.nonzero(rsB == x)[0] for x in need]
                if any(len(l) == 0 for l in lists): continue
                solB, _ = fourlist_hist(B['P'], lists, TB, [0, 1], rng, tries=triesB, log=None)
                if solB is None: continue
                wA = [s * word_from_mask(A['cat'], int(A['masks'][i])) for s, i in zip(sg, sa)]
                wB = [word_from_mask(B['cat'], int(B['masks'][i])) for i in solB]
                if check(L, [wA, wB]):
                    rec = dict(n=4 * L, L=L, groups=[mA, mB], H=[A['H'], B['H']], gens=[gA, gB],
                               groups_words=[[''.join('+' if v > 0 else '-' for v in w) for w in wA],
                                             [''.join('+' if v > 0 else '-' for v in w) for w in wB]],
                               rowsums=[[int(w.sum()) for w in wA], [int(w.sum()) for w in wB]])
                    json.dump(rec, open(f'twogroup_{4*L}.json', 'w'), indent=1)
                    log(f'FOUND {rec["groups"]} rowsums {rec["rowsums"]} {time.time()-t0:.0f}s'); return rec
                log('B hit failed check?!')
        log(f'A-solution done; tried {len(tried)} row-sum targets {time.time()-t0:.0f}s')
    log('none')

if __name__ == '__main__':
    L, mA, mB = [int(x) for x in sys.argv[1:4]]
    gA = [int(x) for x in sys.argv[4].split(',')]; gB = [int(x) for x in sys.argv[5].split(',')]
    main(L, mA, gA, mB, gB, logf=open(f'logs/twogroup_{4*int(sys.argv[1])}_{mA}_{mB}.log', 'a'))
