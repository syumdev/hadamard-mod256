"""Multigroup GS (Lemma A / checkGSN 256) with two group types: gA copies of Z_mA (identical words)
and gB copies of Z_mB, gA*mA + gB*mB = L, gA + gB >= 3.  For >= 3 groups Lemma A's premises are
equivalent (kit r1 README) to: per group P1 (combined PAF = 4m - 4L mod 256); every group has
sum_i k_ai = K (mod 128) with K = L (mod 64); k_ai - k_bi independent of i (mod 128), where k = number
of -1 entries.  Type A solutions are collected, then type B is searched with its word lists
restricted to k = k_Ai + c (mod 128), c in {0,32,64,96} (either word sign).  Hits are re-checked
with the independent checkGSN re-implementation mg_cyc.check on the explicit groups."""
import numpy as np, sys, json, itertools as it, time
from search import word_from_mask
from fourlist import fourlist_hist
from twogroup import space
from mg_cyc import check
M = 256

def main(L, mA, gensA, gA, mB, gensB, gB, triesA=40, wantA=60, triesB=6, seed=1, logf=None, sub=1 << 21):
    log = (lambda s: print(s, file=logf, flush=True)) if logf else print
    assert gA * mA + gB * mB == L and gA + gB >= 3
    rng = np.random.default_rng(seed); t0 = time.time()
    A = space(mA, gensA, sub, rng); B = space(mB, gensB, sub, rng)
    log(f'L={L} A={gA}x{mA} cats={A["c"]} classes={A["classes"]} | B={gB}x{mB} cats={B["c"]} classes={B["classes"]}')
    TA = np.full(A['P'].shape[1], (4 * mA - 4 * L) % M, dtype=np.int64)
    TB = np.full(B['P'].shape[1], (4 * mB - 4 * L) % M, dtype=np.int64)
    LA = np.arange(len(A['masks']))
    solsA, _ = fourlist_hist(A['P'], [LA] * 4, TA, [0, 1], rng, tries=triesA, want=wantA)
    if not solsA: log(f'no A solutions {time.time()-t0:.0f}s'); return None
    log(f'A solutions: {len(solsA)} {time.time()-t0:.0f}s')
    kB = ((mB - B['rs']) // 2)  # k of each B word; negated word has mB - k
    tried = set()
    for sa in solsA:
        kA0 = [int((mA - A['rs'][i]) // 2) for i in sa]
        for sg in it.product((0, 1), repeat=4):  # 1 = negate word (k -> mA - k)
            kA = [mA - k if s else k for s, k in zip(sg, kA0)]
            if (sum(kA) - L) % 64: continue
            for c in (0, 32, 64, 96):
                need = tuple((k + c) % 128 for k in kA)
                if need in tried: continue
                tried.add(need)
                lists = [np.nonzero(((kB % 128) == x) | (((mB - kB) % 128) == x))[0] for x in need]
                if any(len(l) == 0 for l in lists): continue
                solB, _ = fourlist_hist(B['P'], lists, TB, [0, 1], rng, tries=triesB)
                if solB is None: continue
                wA = [(-1 if s else 1) * word_from_mask(A['cat'], int(A['masks'][i])) for s, i in zip(sg, sa)]
                wB = []
                for x, i in zip(need, solB):
                    w = word_from_mask(B['cat'], int(B['masks'][i]))
                    if ((mB - int(w.sum())) // 2) % 128 != x: w = -w
                    wB.append(w)
                groups = [wA] * gA + [wB] * gB
                if check(L, groups):
                    rec = dict(n=4 * L, L=L, types=[[mA, gA, gensA], [mB, gB, gensB]],
                               groups_words=[[''.join('+' if v > 0 else '-' for v in w) for w in g] for g in groups],
                               k=[[int((len(w) - w.sum()) // 2) for w in wA], [int((len(w) - w.sum()) // 2) for w in wB]])
                    json.dump(rec, open(f'multitype_{4*L}.json', 'w'), indent=1)
                    log(f'FOUND {rec["types"]} k={rec["k"]} {time.time()-t0:.0f}s'); return rec
                log('B hit failed independent check')
    log(f'none (tried {len(tried)} k-targets) {time.time()-t0:.0f}s')

if __name__ == '__main__':
    L = int(sys.argv[1]); mA, gA, mB, gB = [int(x) for x in sys.argv[2:6]]
    gensA = [int(x) for x in sys.argv[6].split(',')]; gensB = [int(x) for x in sys.argv[7].split(',')]
    main(L, mA, gensA, gA, mB, gensB, gB, logf=open(f'logs/multitype_{4*L}.log', 'a'))
