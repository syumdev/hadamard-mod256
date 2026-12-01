"""Round-6 rank-2/4 GS-of-circulants patch search on cyclic Z_p with multiplier-orbit words.
t=2: P_W0 + P_W1 == 2 - s ; t=4: sum of 4 PAFs == 4 - s (mod 256) at all nonzero shifts;
all word sums equal residue r in {1,129} mod 256.  Seeds: exact Paley I/II of order s = n - t(p-1)."""
import json, sys, numpy as np, itertools as it, time, sympy as sp
from orbit_paf import units, subgroup_gen, orbits, struct
T = [668,716,1132,1388,1916,2092,2148,2284,2292,2636,3460,3732,4844,5732,6108,6644,9172,2884,7828,10492]
MAXORB = int(sys.argv[1]) if len(sys.argv) > 1 else 13
def pp(q): return len(sp.factorint(q)) == 1
def paley(s):
    if s >= 4 and pp(s - 1) and (s - 1) % 4 == 3: return ('I', s - 1)
    if s % 2 == 0 and s // 2 - 1 >= 5 and pp(s // 2 - 1) and (s // 2 - 1) % 4 == 1: return ('II', s // 2 - 1)
need = {}
for n in T:
    for t in (2, 4):
        for p in range(129, n, 128):
            s = n - t * (p - 1)
            if s < 4: break
            if paley(s): need.setdefault((p, t), {}).setdefault(s % 256, []).append((n, s, paley(s)))
log = open('gs_hits.jsonl', 'a')
for (p, t) in sorted(need):
    resd = need[(p, t)]
    U = units(p); subs = {tuple(subgroup_gen(p, [g])) for g in U}
    for HW in sorted(subs, key=len, reverse=True):
        orb, lab = orbits(p, HW)
        if len(orb) > MAXORB: continue
        HS = subgroup_gen(p, list(HW) + [p - 1]); oS, lS = orbits(p, HS)
        reps = [o[0] for o in oS[1:]]
        N = struct(p, orb, lab); sizes = np.array([len(o) for o in orb]); k = len(orb)
        masks = np.arange(1 << k); V = 1 - 2 * ((masks[:, None] >> np.arange(k)) & 1)
        P = np.einsum('kcd,wc,wd->wk', N, V, V, optimize=True)[:, [lab[u] for u in reps]] % 256
        r = (V @ sizes) % 256
        t0 = time.time(); nh = 0
        for rr in (1, 129):
            idx = np.where(r == rr)[0]
            if not len(idx): continue
            Pi = P[idx]
            if t == 2:
                tab = {Pi[j].tobytes(): j for j in range(len(idx))}
                for sres, lst in resd.items():
                    c = (2 - sres) % 256
                    for j in range(len(idx)):
                        q = tab.get(((c - Pi[j]) % 256).tobytes())
                        if q is not None:
                            rec = dict(p=p, t=t, residue=sres, HW=list(HW), r=rr, masks=[int(masks[idx[j]]), int(masks[idx[q]])], targets=lst)
                            log.write(json.dumps(rec) + '\n'); log.flush(); nh += 1; print('HIT', p, t, sres, len(HW), rec['masks'], lst, flush=True); break
            else:
                if len(idx) > 6000: continue
                # pair sums
                I, J = np.triu_indices(len(idx))
                S = (Pi[I] + Pi[J]) % 256
                tab = {}
                for q in range(len(I)): tab.setdefault(S[q].tobytes(), q)
                for sres, lst in resd.items():
                    c = (4 - sres) % 256
                    need_ = (c - S) % 256
                    for q in range(len(I)):
                        z = tab.get(need_[q].tobytes())
                        if z is not None:
                            ms = [int(masks[idx[x]]) for x in (I[q], J[q], I[z], J[z])]
                            rec = dict(p=p, t=t, residue=sres, HW=list(HW), r=rr, masks=ms, targets=lst)
                            log.write(json.dumps(rec) + '\n'); log.flush(); nh += 1; print('HIT', p, t, sres, len(HW), ms, lst, flush=True); break
        print(f'p={p} t={t} |HW|={len(HW)} orb={k} res={sorted(resd)} hits={nh} {time.time()-t0:.1f}s', flush=True)
