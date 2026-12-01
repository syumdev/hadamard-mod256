"""Sweep dyadic options from plan.json over cyclic Z_p orbit families (odd-order multiplier subgroups
with at most MAXORB W-orbits). Records hits to sweep_hits.jsonl."""
import json, sys, numpy as np, itertools as it, time
from orbit_paf import units, subgroup_gen, orbits, struct
MAXORB = int(sys.argv[1]) if len(sys.argv) > 1 else 22
plan = json.load(open('plan.json'))
need = {}
for n, opts in plan.items():
    for h, p, s, res, sd in opts:
        need.setdefault((p, h), set()).add(res)
def family(p, H):
    orb, lab = orbits(p, H); N = struct(p, orb, lab)
    return orb, lab, N, np.array([len(o) for o in orb])
def words(N, sizes, k):
    masks = np.arange(1 << k, dtype=np.int64)
    V = (1 - 2 * ((masks[:, None] >> np.arange(k)[None, :]) & 1)).astype(np.int64)
    P = np.einsum('kcd,wc,wd->wk', N, V, V, optimize=True)
    return masks, P, V @ sizes
cache = {}
def subgroups(p):
    U = units(p); S = set()
    for g in U:
        H = tuple(subgroup_gen(p, [g]))
        S.add(H)
    # products of two cyclic odd subgroups
    L = sorted(S)
    for A, B in it.combinations(L, 2):
        H = tuple(subgroup_gen(p, [A[1] if len(A) > 1 else 1, B[1] if len(B) > 1 else 1]))
        S.add(H)
    return sorted(S, key=len, reverse=True)
log = open('sweep_hits.jsonl', 'a')
for (p, h) in sorted(need):
    res_list = sorted(need[(p, h)]); t = 2 * h
    for HW in subgroups(p):
        k = 1 + (p - 1 + len(HW) - 1) // len(HW)
        orbW, labW = orbits(p, HW)
        if len(orbW) > MAXORB: continue
        HS = subgroup_gen(p, list(HW) + [p - 1])
        oW, lW, NW, sW = family(p, HW); oS, lS, NS, sS = family(p, HS)
        reps = [o[0] for o in oS[1:]]
        mW, PW, rW = words(NW, sW, len(oW)); mS, PS, rS = words(NS, sS, len(oS))
        PWr = PW[:, [lW[u] for u in reps]] % 256; PSr = PS[:, [lS[u] for u in reps]] % 256
        t0 = time.time(); nh = 0
        for resVZ in (1, 129):
            iS = np.where(rS % 256 == resVZ)[0]
            if len(iS) > 2048:   # too many symmetric words: keep only constant-on-nonzero words (J, 2delta-J)
                iS = np.array([i for i in iS if len(set(((mS[i] >> np.arange(1, len(oS))) & 1).tolist())) == 1])
            if h == 1:
                iW = np.where(rW % 256 == resVZ)[0]   # W,Z same residue
                Aset = {PSr[z].tobytes(): (z, z) for z in iS}  # V unused
            else:
                iW = np.where(np.isin(rW % 256, [1, 129]))[0]
                Aset = {}
                for v in iS:
                    X = ((h - 1) * PSr[v][None, :] + PSr[iS]) % 256
                    for j, z in enumerate(iS):
                        Aset.setdefault(X[j].tobytes(), (v, z))
            B = (h * PWr[iW]) % 256
            for sres in res_list:
                c = (t - sres) % 256
                need_ = ((c - B) % 256).astype(np.int64)
                for j in range(need_.shape[0]):
                    hit = Aset.get(need_[j].tobytes())
                    if hit:
                        rec = dict(p=p, h=h, t=t, residue=sres, HW=list(HW), VZsum=resVZ,
                                   W=int(mW[iW[j]]), V=int(mS[hit[0]]), Z=int(mS[hit[1]]),
                                   nW=len(oW), nS=len(oS))
                        log.write(json.dumps(rec) + '\n'); log.flush(); nh += 1
                        print('HIT', p, h, sres, len(HW), rec['W'], rec['V'], rec['Z'], flush=True)
                        break
        print(f'p={p} h={h} |HW|={len(HW)} orbW={len(oW)} orbS={len(oS)} res={res_list} hits={nh} {time.time()-t0:.1f}s', flush=True)
