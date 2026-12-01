import json, sys, random, numpy as np, subprocess
from fields import OrbitGroup
qs = [int(x) for x in sys.argv[1].split('x')]; KMIN, KMAX, TRIES = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rnd = random.Random(11); seen = set()
for trial in range(TRIES):
    gens = [[rnd.randrange(q - 1) for q in qs] for _ in range(rnd.choice([1, 1, 2]))]
    G = OrbitGroup(qs, gens)
    if not (KMIN <= G.k <= KMAX): continue
    key = hash(tuple(G.lab.tolist()))
    if key in seen: continue
    seen.add(key)
    subprocess.run([sys.executable, 'scan.py', json.dumps(dict(qs=qs, gens=gens)), 'x'.join(map(str, qs))])
