"""resmap2 with general (diagonal) multiplier subgroups: random 1-2 generator exponent vectors."""
import json, sys, numpy as np, itertools as it, sympy as sp, random
from fields import OrbitGroup
import resmap2core as core
specs = [tuple(int(y) for y in x.split('x')) for x in sys.argv[1].split(',')]
MAXK = int(sys.argv[2]); TRIES = int(sys.argv[3])
out = open('resmap3.jsonl', 'a'); rnd = random.Random(7)
for qs in specs:
    seen = set()
    for trial in range(TRIES):
        ng = rnd.choice([1, 1, 2])
        gens = [[rnd.randrange(q - 1) for q in qs] for _ in range(ng)]
        G = OrbitGroup(qs, gens)
        if G.k > MAXK or G.k < 5: continue
        key = tuple(np.unique(G.lab, return_index=True)[1].tolist()) + tuple(G.lab[:50].tolist())
        part = tuple(G.lab.tolist())
        h = hash(part)
        if h in seen: continue
        seen.add(h)
        res = core.analyse(G)
        rec = dict(qs=qs, gens=gens, p=G.p, k=G.k, res=res)
        out.write(json.dumps(rec) + '\n'); out.flush()
        triv = {4, 12, 20, 28, 36, 60, 68, 124}
        nt = {f: sorted(int(x) for x in v if int(x) not in triv) for f, v in res.items()}
        print(qs, gens, G.k, {f: v for f, v in nt.items() if v}, flush=True)
