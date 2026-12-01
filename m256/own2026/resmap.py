"""Residue map for the dyadic family on cyclic Z_p: which seed residues s (mod 256, s = 4 mod 8) admit
W,V,Z orbit words with h*P_W + (h-1)*P_V + P_Z == t - s at all nonzero shifts (sum rules as in r6)."""
import json, sys, numpy as np, itertools as it, time
from orbit_paf import units, subgroup_gen, orbits, struct
P_LIST = [int(x) for x in sys.argv[1].split(',')]; MAXORB = int(sys.argv[2]); HS_LIST = [1, 2, 4, 8, 16]
out = open('resmap.jsonl', 'a')
def fam(p, H):
    orb, lab = orbits(p, H); N = struct(p, orb, lab); sz = np.array([len(o) for o in orb]); k = len(orb)
    m = np.arange(1 << k); V = 1 - 2 * ((m[:, None] >> np.arange(k)) & 1)
    return orb, lab, m, np.einsum('kcd,wc,wd->wk', N, V, V, optimize=True), (V @ sz) % 256
for p in P_LIST:
    subs = {tuple(subgroup_gen(p, [g])) for g in units(p)}
    for HW in sorted(subs, key=len, reverse=True):
        oW, lW = orbits(p, HW)
        if len(oW) > MAXORB: continue
        HS = tuple(subgroup_gen(p, list(HW) + [p - 1]))
        oW, lW, mW, PW, rW = fam(p, HW); oS, lS, mS, PS, rS = fam(p, HS)
        reps = [o[0] for o in oS[1:]]
        PW = PW[:, [lW[u] for u in reps]] % 256; PS = PS[:, [lS[u] for u in reps]] % 256
        for h in HS_LIST:
            t = 2 * h; found = {}
            for rr in (1, 129):
                iS = np.where(rS == rr)[0]
                if len(iS) > 2048:
                    iS = np.array([i for i in iS if len(set(((mS[i] >> np.arange(1, len(oS))) & 1).tolist())) == 1], dtype=np.int64)
                iW = np.where(rW == rr)[0] if h == 1 else np.where(np.isin(rW, [1, 129]))[0]
                if h == 1:
                    A = PS[iS]; Ai = [(z, z) for z in iS]
                else:
                    A = ((h - 1) * PS[iS][:, None, :] + PS[iS][None, :, :]).reshape(-1, PS.shape[1]) % 256
                    Ai = list(it.product(iS, iS))
                DA = {}
                for j in range(len(A)):
                    DA.setdefault(((A[j] - A[j][0]) % 256).tobytes(), {}).setdefault(int(A[j][0]), j)
                B = (h * PW[iW]) % 256
                for j in range(len(B)):
                    key = ((-(B[j] - B[j][0])) % 256).tobytes()
                    d = DA.get(key)
                    if d:
                        for a0, ja in d.items():
                            c = (int(B[j][0]) + a0) % 256; s = (t - c) % 256
                            if s % 8 == 4 and s not in found:
                                v, z = Ai[ja]
                                found[s] = dict(W=int(mW[iW[j]]), V=int(mS[v]), Z=int(mS[z]), VZsum=rr)
            rec = dict(p=p, h=h, HW=list(HW), nW=len(oW), nS=len(oS), residues={str(k): v for k, v in sorted(found.items())})
            out.write(json.dumps(rec) + '\n'); out.flush()
            print(p, h, len(HW), len(oW), sorted(found), flush=True)
