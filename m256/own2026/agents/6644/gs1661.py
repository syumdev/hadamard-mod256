"""Seedless single-group GS search on Z_1661 at modulus 256 (multigroup GS lemma, k=1):
four +-1 words constant on orbits of a multiplier subgroup H <= (Z/1661)^*, combined PAF == 0
(mod 256) at every nonzero shift.  Exhaustive pair-sum matching over distinct PAF vectors
(or 4-list sampling when too many).  Every hit is re-checked by a direct full PAF."""
import numpy as np, math, itertools as it, sys, json, time, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
L = 1661
U = [u for u in range(1, L) if math.gcd(u, L) == 1]
def gen(gens):
    S = {1}; fr = [1]
    while fr:
        x = fr.pop()
        for g in gens:
            y = x * g % L
            if y not in S: S.add(y); fr.append(y)
    return frozenset(S)
def allsubs():
    cyc = {}
    for g in U: cyc.setdefault(gen([g]), (g,))
    subs = dict(cyc)
    for (H1, g1), (H2, g2) in it.combinations(list(cyc.items()), 2):
        subs.setdefault(gen([g1[0], g2[0]]), (g1[0], g2[0]))
    return subs
def cats_of(H):
    cat = -np.ones(L, dtype=np.int64); c = 0
    for x in range(L):
        if cat[x] < 0:
            for h in H: cat[x * h % L] = c
            c += 1
    return cat, c
def setup(cat, c):
    # class reps: orbits of nonzero shifts under H and -1
    seen = set(); reps = []
    for u in range(1, L):
        if u in seen: continue
        cu = cat[u]; o = set(np.nonzero(cat == cu)[0].tolist()); o |= {(L - y) % L for y in o}
        seen |= o; reps.append(u)
    N = np.zeros((len(reps), c, c), dtype=np.int64)
    x = np.arange(L)
    for k, u in enumerate(reps):
        np.add.at(N[k], (cat, cat[(x + u) % L]), 1)
    return reps, N
def pafs(c, N, masks):
    R = N.shape[0]; Nf = N.reshape(R, -1).T
    out = np.zeros((len(masks), R), dtype=np.int64)
    for s in range(0, len(masks), 1 << 14):
        m = masks[s:s + (1 << 14)]
        V = 1 - 2 * ((m[:, None] >> np.arange(c)[None, :]) & 1)
        VV = (V[:, :, None] * V[:, None, :]).reshape(len(m), -1)
        out[s:s + len(m)] = (VV @ Nf) % 256
    return out
def fullcheck(ws):
    S = np.zeros(L, dtype=np.int64)
    for w in ws: S += np.array([int(w @ np.roll(w, -u)) for u in range(L)])
    return bool(S[0] == 4 * L and np.all(S[1:] % 256 == 0)), S
def exhaust(P, masks, cap=6e7):
    # distinct PAF vectors
    key = [r.tobytes() for r in P.astype(np.uint8)]
    rep = {}
    for i, k in enumerate(key): rep.setdefault(k, i)
    idx = np.array(list(rep.values())); D = P[idx]
    n = len(idx)
    if n * (n + 1) / 2 > cap: return 'toomany', n
    I, J = np.triu_indices(n)
    tab = {}
    for s in range(0, len(I), 1 << 22):
        S = ((D[I[s:s+(1<<22)]] + D[J[s:s+(1<<22)]]) % 256).astype(np.uint8)
        for q, row in enumerate(S): tab.setdefault(row.tobytes(), s + q)
    for k, q in tab.items():
        v = np.frombuffer(k, dtype=np.uint8).astype(np.int64)
        z = tab.get(((-v) % 256).astype(np.uint8).tobytes())
        if z is not None:
            return 'hit', [int(masks[idx[I[q]]]), int(masks[idx[J[q]]]), int(masks[idx[I[z]]]), int(masks[idx[J[z]]])]
    return 'none', n
if __name__ == '__main__':
    cmin, cmax = int(sys.argv[1]), int(sys.argv[2])
    log = open('gs1661.log', 'a')
    subs = allsubs()
    items = []
    for H, g in subs.items():
        cat, c = cats_of(H)
        if cmin <= c <= cmax: items.append((c, len(H), (L - 1) in H, g, H, cat))
    items.sort(key=lambda z: (z[0], z[2]))
    for c, h, neg, g, H, cat in items:
        t0 = time.time()
        reps, N = setup(cat, c)
        z0 = cat[0]
        masks = np.array([m for m in range(1 << c) if not (m >> z0) & 1], dtype=np.int64)
        P = pafs(c, N, masks)
        st, info = exhaust(P, masks)
        msg = f'c={c} |H|={h} -1inH={neg} gens={g} classes={len(reps)} words={len(masks)} -> {st} {info} {time.time()-t0:.1f}s'
        print(msg, flush=True); log.write(msg + '\n'); log.flush()
        if st == 'hit':
            ws = [1 - 2 * ((m >> cat) & 1) for m in info]
            ok, S = fullcheck(ws)
            print('FULLCHECK', ok, flush=True); log.write(f'FULLCHECK {ok}\n'); log.flush()
            if ok:
                json.dump(dict(L=L, gens=list(g), masks=info, cats=cat.tolist(), row_sums=[int(w.sum()) for w in ws],
                               words=[''.join('+' if v > 0 else '-' for v in w) for w in ws]), open(f'gs1661_hit_{c}_{h}.json', 'w'))
