import numpy as np, json, time
from build_dyadic import paley
from corner_dfs import find, apply
am = json.load(open('amicable_t8_x2_y5.json')); M = np.array(am['M']); N = np.array(am['N'])
typ = np.where(N != 0, 1, np.where(M != 0, 2, 0))
P = np.where(typ == 1, M, np.where(typ == 2, M // 2, 1)); free = typ == 0
H = paley('I', 379)
t0 = time.time(); sol = find(H, P, free, np.random.default_rng(1))
X = apply(H, sol); A = X[:8, :8]
print(sol is not None, np.all(A[~free] == P[~free]), time.time() - t0)
# random 12x12 pattern with one free per row
rng = np.random.default_rng(2); P = rng.choice([-1, 1], (12, 12)); free = np.zeros((12, 12), bool); free[np.arange(12), rng.permutation(12)] = True
t0 = time.time(); sol = find(H, P, free, rng, max_nodes=200000, branch=8); print('12x12 random', sol is not None, time.time() - t0)
X = apply(H, sol); A = X[:12, :12]; print('verify 12', np.all(A[~free] == P[~free]))
for t in (16, 20, 22):
    P = rng.choice([-1, 1], (t, t)); free = np.zeros((t, t), bool); free[np.arange(t), rng.permutation(t)] = True
    for nm, q in (('I', 379), ('I', 2011)):
        H = paley(nm, q); t0 = time.time(); sol = find(H, P, free, rng, max_nodes=300000, branch=8)
        ok = sol is not None and np.all(apply(H, sol)[:t, :t][~free] == P[~free])
        print(t, q, ok, round(time.time() - t0, 2))
