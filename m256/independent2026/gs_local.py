"""Local (tabu) search for four +-1 words of length q (cyclic group Z_q) whose combined
periodic autocorrelation is = 0 (mod 256) at every nonzero shift.  This is exactly premise 1 of
the cyclic GS lemma at modulus 256 (lean GSCheck.okP1 with one group), giving MH256(4q).
No external data: words start from a seeded pseudo-random state."""
import numpy as np, sys, json, time

def paf(w):
    q = len(w); return np.array([int(w @ np.roll(w, -u)) for u in range(q)])

def cres(S):  # centered residue mod 256
    return ((S + 128) % 256) - 128

def search(q, seed, maxit=200000, tabu=None, log=True):
    rng = np.random.default_rng(seed)
    W = rng.choice([-1, 1], size=(4, q)).astype(np.int64)
    h = (q - 1) // 2; us = np.arange(1, h + 1)
    idx = np.arange(q)
    plus = (idx[:, None] + us[None, :]) % q   # x+u
    minus = (idx[:, None] - us[None, :]) % q  # x-u
    S = sum(np.array([int(W[k] @ np.roll(W[k], -u)) for u in us]) for k in range(4))
    tabu = tabu or max(8, q // 6)
    T = np.zeros((4, q), dtype=np.int64)
    best = None; t0 = time.time()
    for it in range(maxit):
        cur = cres(S); cost = int((cur ** 2).sum())
        if best is None or cost < best: best = cost
        if cost == 0:
            return W, it
        # deltas for every flip
        D = -2 * W[:, :, None] * (W[:, plus] + W[:, minus])  # 4 x q x h
        new = cres(S[None, None, :] + D)
        c = (new ** 2).sum(axis=2)
        c = np.where(T > it, np.iinfo(np.int64).max, c)
        k, x = np.unravel_index(np.argmin(c), c.shape)
        S = S + D[k, x]; W[k, x] = -W[k, x]
        T[k, x] = it + tabu + rng.integers(0, 5)
        if log and it % 2000 == 0:
            print(f'q={q} seed={seed} it={it} cost={cost} best={best} {time.time()-t0:.0f}s', flush=True)
    return None, maxit

def check(W):
    q = W.shape[1]; S = sum(paf(W[k]) for k in range(4))
    return bool(S[0] == 4 * q and np.all(S[1:] % 256 == 0)), S

if __name__ == '__main__':
    q = int(sys.argv[1]); seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    while True:
        W, it = search(q, seed)
        if W is not None:
            ok, S = check(W)
            vals, cnt = np.unique(S[1:], return_counts=True)
            rec = dict(n=4 * q, q=q, seed=seed, iters=int(it), ok=ok,
                       nonzero_paf_dist={int(v): int(c) for v, c in zip(vals, cnt)},
                       words=[''.join('+' if v > 0 else '-' for v in W[k]) for k in range(4)])
            print(json.dumps(rec), flush=True)
            json.dump(rec, open(f'gs_words_{4*q}.json', 'w'), indent=1)
            break
        seed += 1000
