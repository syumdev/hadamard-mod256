"""Own code: mod-256 bordered GS search for n = 2636 = 4 + 4*658 over Z_658 (Lean L4Check.checkBord 2636 1 658):
four +-1 words on Z_658 with sum_i PAF_i(u) = -4 (mod 256) for all u != 0 and word sums = (2,0,0,0) (mod 256).
Words are constant on the orbits of a multiplier subgroup H <= (Z/658)^* (given by generators).
Exhaustive meet-in-the-middle over orbit sign assignments (hash join + exact re-check).
Usage: python3 bord658.py g1,g2,...   [ALL=1 to collect all hits]"""
import sys, json, math, os, time, numpy as np
n = 658
gens = [int(x) for x in sys.argv[1].split(',')]
def gen(gs):
    H = {1}; fr = [1]
    while fr:
        x = fr.pop()
        for g in gs:
            y = x * g % n
            if y not in H: H.add(y); fr.append(y)
    return sorted(H)
H = gen(gens); Hn = gen(gens + [n - 1])
cat = -np.ones(n, dtype=np.int64); orbs = []
for x in range(n):
    if cat[x] < 0:
        o = sorted({x * h % n for h in H}); cat[o] = len(orbs); orbs.append(o)
c = len(orbs)
reps = []; seen = set()
for x in range(1, n):
    if x not in seen:
        o = {x * h % n for h in Hn}; seen |= o; reps.append(x)
xs = np.arange(n)
N = np.zeros((len(reps), c, c), dtype=np.int64)
for r, u in enumerate(reps): np.add.at(N[r], (cat, cat[(xs + u) % n]), 1)
sz = np.bincount(cat, minlength=c)
print(f'|H|={len(H)} -1inH={(n-1) in H} orbits={c} classes={len(reps)}', flush=True)
masks = np.arange(1 << c, dtype=np.int64)
P = np.zeros((len(masks), len(reps)), dtype=np.int64); rs = np.zeros(len(masks), dtype=np.int64)
for s in range(0, len(masks), 1 << 14):
    m = masks[s:s + (1 << 14)]
    V = 1 - 2 * ((m[:, None] >> np.arange(c)[None, :]) & 1)
    P[s:s + len(m)] = np.einsum('mi,rij,mj->mr', V, N, V); rs[s:s + len(m)] = V @ sz
Pm = P % 256
Z = np.where(rs % 256 == 0)[0]; T = np.where(rs % 256 == 2)[0]
print('rsum=0:', len(Z), 'rsum=2:', len(T), flush=True)
rng = np.random.default_rng(7); coef = rng.integers(1, 2**62, size=len(reps), dtype=np.int64) | 1
def h(X):
    with np.errstate(over='ignore'): return ((X % 256) * coef).sum(1)
# right side: unordered pairs (a<=b) from Z with key of (-4 - Pa - Pb)
t0 = time.time()
I, J = np.triu_indices(len(Z)); I = Z[I]; J = Z[J]
kr = h(-4 - Pm[I] - Pm[J]); order = np.argsort(kr); kr = kr[order]; I = I[order]; J = J[order]
print('right pairs', len(kr), f'{time.time()-t0:.0f}s', flush=True)
sols = []
for i0 in T:
    kl = h(Pm[i0][None, :] + Pm[Z])
    pos = np.searchsorted(kr, kl); pos[pos >= len(kr)] = len(kr) - 1
    hit = np.where(kr[pos] == kl)[0]
    for b in hit:
        q = [int(i0), int(Z[b]), int(I[pos[b]]), int(J[pos[b]])]
        if np.all((Pm[q].sum(0) + 4) % 256 == 0):
            sols.append(q); break
    if sols and not os.environ.get('ALL'): break
print('solutions', len(sols), f'{time.time()-t0:.0f}s', flush=True)
if sols:
    q = sols[0]; ws = [1 - 2 * ((masks[m] >> cat) & 1) for m in q]
    tot = np.zeros(n, dtype=np.int64)
    for w in ws:
        for u in range(n): tot[u] += int(w @ np.roll(w, -u))
    assert tot[0] == 4 * n and np.all((tot[1:] + 4) % 256 == 0)
    assert [int(w.sum()) % 256 for w in ws] == [2, 0, 0, 0]
    out = dict(n=2636, t=1, s=n, H=H, H_gens=gens, masks=q, row_sums=[int(w.sum()) for w in ws],
               totals=sorted(set(int(x) for x in tot[1:])),
               words=[''.join('+' if v > 0 else '-' for v in w) for w in ws])
    fn = f'bord658_H{len(H)}_{"_".join(map(str,gens))}.json'; json.dump(out, open(fn, 'w'), indent=1)
    print('WROTE', fn, out['row_sums'], out['totals'])
