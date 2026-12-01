"""Dyadic weighted patch search on Z_p (Round-6 dyadic family, general h).
Condition (README r6): h*PAF_W + (h-1)*PAF_V + PAF_Z == t - s (mod 256) at every nonzero shift,
t = 2h, V and Z symmetric, sums of W in {1,129} mod 256, sums of V,Z equal residue in {1,129}.
W constant on orbits of subgroup HW; V,Z constant on orbits of <HW,-1>.
Usage: dyadic_join.py p h ordHW target_residue[,more]"""
import sys, numpy as np, itertools as it, math, json, time
from orbit_paf import units, subgroup_gen, orbits, struct

def family(p, H):
    orb, lab = orbits(p, H)
    N = struct(p, orb, lab)
    sizes = np.array([len(o) for o in orb])
    return orb, lab, N, sizes

def words(N, sizes, k):
    masks = np.arange(1 << k, dtype=np.int64)
    V = 1 - 2 * ((masks[:, None] >> np.arange(k)[None, :]) & 1)  # (2^k, k)
    P = np.einsum('kcd,wc,wd->wk', N, V, V)
    r = V @ sizes
    return masks, V, P, r

def main():
    p, h, ordW = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    targets = [int(x) for x in sys.argv[4].split(',')]
    t = 2 * h
    U = units(p)
    HWs = set()
    for g in U:
        H = subgroup_gen(p, [g])
        if len(H) == ordW and (p - 1) not in H: HWs.add(tuple(H))
    out = []
    for HW in sorted(HWs):
        HS = subgroup_gen(p, list(HW) + [p - 1])
        oW, lW, NW, sW = family(p, HW)
        oS, lS, NS, sS = family(p, HS)
        # shift classes: HS-orbits of nonzero u; representative u
        reps = [o[0] for o in oS[1:]] if oS[0] == [0] else None
        # PAF of W at each rep: W-orbit index of rep
        repW = [lW[u] for u in reps]
        repS = [lS[u] for u in reps]
        mW, VW, PW, rW = words(NW, sW, len(oW))
        mS, VS, PS, rS = words(NS, sS, len(oS))
        okW = np.isin(rW % 256, [1, 129])
        PWr = PW[:, repW] % 256
        PSr = PS[:, repS] % 256
        print(f'p={p} h={h} |HW|={len(HW)} W-orbits={len(oW)} S-orbits={len(oS)} classes={len(reps)}', flush=True)
        for res in (1, 129):
            iS = np.where(rS % 256 == res)[0]
            # combos (V,Z): (h-1)P_V + P_Z
            A = ((h - 1) * PSr[iS][:, None, :] + PSr[iS][None, :, :]) % 256  # |iS|^2 x classes
            A = A.reshape(-1, A.shape[-1])
            pairs = np.array(list(it.product(iS, iS)))
            keyA = {}
            for idx in range(A.shape[0]):
                keyA.setdefault(A[idx].tobytes(), idx)
            iW = np.where(okW)[0]
            B = (h * PWr[iW]) % 256
            for s_res in targets:
                c = (t - s_res) % 256
                need = (c - B) % 256
                hits = []
                for j in range(need.shape[0]):
                    k = keyA.get(need[j].astype(np.int64).tobytes())
                    if k is not None:
                        hits.append((int(mW[iW[j]]), int(mS[pairs[k][0]]), int(mS[pairs[k][1]])))
                        if len(hits) >= 3: break
                print(f'  VZres={res} s={s_res} c={c}: hits {len(hits)} {hits[:3]}', flush=True)
                if hits:
                    out.append(dict(p=p, h=h, t=t, HW=list(HW), HS=list(HS), residue=s_res, VZsum=res,
                                    hits=hits, W_orbits=oW, S_orbits=oS))
    json.dump(out, open(f'dyadic_hits_p{p}_h{h}_o{ordW}.json', 'w'))

if __name__ == '__main__':
    main()
