"""Simulated annealing for the t = 12 Gaussian coefficient system (see stageAB.py docstring), skew-P ansatz:
  P skew, zero diag, weight 8, P P^T = 8I;  Q = I + Phi (Phi symmetric, weight 2), QP = PQ;
  R symmetric (diag -z, +-1 on P- and F-positions), R^2 + Q^2 = 14 I, RQ = QR, RP = -PR.
Supports fixed per run: zeros = matching {(2k,2k+1)}, F = given 2-regular graph, P = rest.
Usage: sa_coef.py Fgraph seed steps   (Fgraph: 'c12' 12-cycle avoiding matching, 'c4' three 4-cycles, 'rand')"""
import sys, json, numpy as np
kind, seed, steps = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = np.random.default_rng(seed); t = 12; I = np.eye(t, dtype=int)
match = [(2 * k, 2 * k + 1) for k in range(6)]
def fgraph():
    while True:
        if kind == 'c4':   # 4-cycles on pairs (0,1,2,3): 0-2-1-3-0 etc.
            E = []
            for b in range(3):
                a0, a1, c0, c1 = 4 * b, 4 * b + 1, 4 * b + 2, 4 * b + 3
                E += [(a0, c0), (c0, a1), (a1, c1), (c1, a0)]
            return E
        perm = rng.permutation(t); E = [(int(perm[k]), int(perm[(k + 1) % t])) for k in range(t)]
        if kind == 'rand':  # random 2-factor: split into cycles of length >=3
            cuts = sorted(rng.choice(range(3, t - 2), size=rng.integers(0, 3), replace=False).tolist()); E = []; st = 0
            segs = []
            for c in cuts + [t]:
                if c - st >= 3: segs.append(perm[st:c]); st = c
            if st < t: segs[-1] = np.concatenate([segs[-1], perm[st:]]) if segs else perm[st:]
            for sgm in segs: E += [(int(sgm[k]), int(sgm[(k + 1) % len(sgm)])) for k in range(len(sgm))]
        ok = all(min(a, b) % 2 == 0 and max(a, b) == min(a, b) + 1 for a, b in match)
        Es = {frozenset(e) for e in E}
        if len(Es) == len(E) and not any(frozenset(m) in Es for m in match) and all(len(e) == 2 for e in Es): return E
Fe = fgraph(); Fs = np.zeros((t, t), dtype=bool)
for a, b in Fe: Fs[a, b] = Fs[b, a] = True
Zs = np.zeros((t, t), dtype=bool)
for a, b in match: Zs[a, b] = Zs[b, a] = True
Ps = ~(Fs | Zs | I.astype(bool))
assert np.all(Ps.sum(1) == 8)
Pe = [(i, j) for i in range(t) for j in range(i + 1, t) if Ps[i, j]]
Fe = [(i, j) for i in range(t) for j in range(i + 1, t) if Fs[i, j]]
# variables
pv = rng.choice([-1, 1], size=len(Pe)); fv = rng.choice([-1, 1], size=len(Fe))
rpv = rng.choice([-1, 1], size=len(Pe)); rfv = rng.choice([-1, 1], size=len(Fe)); zv = rng.choice([-1, 1], size=t)
def build(pv, fv, rpv, rfv, zv):
    P = np.zeros((t, t), int); Phi = np.zeros((t, t), int); R = np.diag(-zv).astype(int)
    for k, (i, j) in enumerate(Pe): P[i, j] = pv[k]; P[j, i] = -pv[k]; R[i, j] = R[j, i] = rpv[k]
    for k, (i, j) in enumerate(Fe): Phi[i, j] = Phi[j, i] = fv[k]; R[i, j] = R[j, i] = rfv[k]
    return P, I + Phi, R
def cost(P, Q, R):
    c = ((P @ P.T - 8 * I) ** 2).sum() + ((Q @ P - P @ Q) ** 2).sum()
    c += ((R @ R + Q @ Q - 14 * I) ** 2).sum() + ((R @ Q - Q @ R) ** 2).sum() + ((R @ P + P @ R) ** 2).sum()
    return int(c)
V = [pv, fv, rpv, rfv, zv]; cur = cost(*build(*V)); best = cur; T = 8.0
for st in range(steps):
    g = rng.integers(5); k = rng.integers(len(V[g])); V[g][k] *= -1
    c = cost(*build(*V))
    if c <= cur or rng.random() < np.exp((cur - c) / T): cur = c
    else: V[g][k] *= -1
    T = max(0.3, T * 0.99995)
    if cur < best:
        best = cur
    if cur == 0:
        P, Q, R = build(*V)
        json.dump(dict(P=P.tolist(), Q=Q.tolist(), R=R.tolist(), F=Fe, zeros=match), open(f'coef_{kind}_{seed}.json', 'w'))
        print('FOUND', kind, seed, st); sys.exit()
print('best', best, kind, seed)
