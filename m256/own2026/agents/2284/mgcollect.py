"""Collect P1 4-tuples for one group (Z_m, H=<g>) of the 2284 multigroup search and cache them:
cache/P1_<m>_<g>.npz with masks (N x 4) and row sums mod 256 (N x 4).  Usage: mgcollect.py m g iters"""
import sys, os, numpy as np, time
from mg3 import collect
m, g, iters = map(int, sys.argv[1:4]); os.makedirs('cache', exist_ok=True)
logf = open(f'logs/collect_{m}_{g}.log', 'a'); log = lambda s: print(s, file=logf, flush=True)
t0 = time.time(); A, cat, c = collect(m, g, iters, np.random.default_rng(m * 1000 + g), log)
if A is None: log('none'); sys.exit()
M, R = A
# keep one representative per (r-multiset) ordering class is not safe; keep all, but dedupe exact rows
np.savez(f'cache/P1_{m}_{g}.npz', masks=M.astype(np.int64), r=R.astype(np.int64))
log(f'saved {len(M)} tuples {time.time()-t0:.0f}s')
