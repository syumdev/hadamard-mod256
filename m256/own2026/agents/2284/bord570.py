"""Mod-256 bordered GS (Lean L4Check.checkBord 2284 1 570) on Z_570: four +-1 words constant on
orbits of a multiplier subgroup H <= (Z/570)^* (-1 not in H); combined PAF == -4 (mod 256) at all
u != 0, word sums == (2,0,0,0) (mod 256).  4-list search (independent2026 fourlist_hist), exact
recheck.  No external data is read.  Usage: bord570.py g1,g2 tries seed"""
import sys, os, json, time, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from search import Group, setup, word_from_mask
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
from fourlist import fourlist_hist
L = 570
gens = [int(x) for x in sys.argv[1].split(',')]; tries = int(sys.argv[2]); seed = int(sys.argv[3])
logf = open(f'logs/bord570_{sys.argv[1]}_s{seed}.log', 'a'); log = lambda s: print(s, file=logf, flush=True)
H = gen_subgroup(L, gens); assert (L - 1) not in H
cat = orbit_cats(L, H); G = Group([L]); c, sizes, Nrep, reps = setup(G, cat)
masks = np.arange(1 << c, dtype=np.int64)
V = 1 - 2 * ((masks[:, None] >> np.arange(c)[None, :]) & 1)
rs = (V @ sizes) % 256
P = pafs(c, Nrep, masks).astype(np.int16)
A = np.nonzero(rs == 2)[0]; Z = np.nonzero(rs == 0)[0]
log(f'H gens={gens} |H|={len(H)} cats={c} classes={len(reps)} sum2={len(A)} sum0={len(Z)}')
rng = np.random.default_rng(seed); t0 = time.time()
T = np.full(P.shape[1], 252, dtype=np.int64)
sol, it = fourlist_hist(P, [A, Z, Z, Z], T, [0, 1], rng, tries=tries, log=log, t0=t0)
if sol is None: log('none'); sys.exit()
ws = [word_from_mask(cat, int(masks[i])) for i in sol]
S = np.zeros(L, dtype=np.int64)
for w in ws: S += np.array([int(w @ np.roll(w, -u)) for u in range(L)])
ok = bool(S[0] == 4 * L and np.all((S[1:] + 4) % 256 == 0) and [int(w.sum()) % 256 for w in ws] == [2, 0, 0, 0])
vals, cnt = np.unique(S[1:], return_counts=True)
rec = dict(n=2284, t=1, s=L, H=sorted(H), H_gens=gens, masks=[int(masks[i]) for i in sol], ok=ok,
           row_sums=[int(w.sum()) for w in ws], nonzero_paf_dist={int(v): int(n) for v, n in zip(vals, cnt)},
           words=[''.join('+' if v > 0 else '-' for v in w) for w in ws])
log('RESULT ' + str({k: v for k, v in rec.items() if k not in ('words', 'H')}))
if ok: json.dump(rec, open(f'bord570_{sys.argv[1]}.json', 'w'), indent=1)
