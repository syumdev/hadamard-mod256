import json, sys, time
from sympy import factorint
from atlas import atlas
def fams(p):
    f = factorint(p)
    if any(e > 1 for e in f.values()): return []
    ps = sorted(f)
    if len(ps) == 1:
        q = ps[0]; return [(q, 1, e, 2) for e in (2, 4, 8, 16) if (q - 1) % e == 0]
    if len(ps) != 2: return []
    a, b = ps; L = []
    for ea in (2, 3, 4, 6):
        for eb in (2, 3, 4, 6):
            if (a - 1) % ea or (b - 1) % eb: continue
            if (ea + 1) * (eb + 1) <= 16: L.append((a, b, ea, eb))
    return L
if __name__ == '__main__':
  pmax = int(sys.argv[1]); out = open(sys.argv[2], 'a')
  for p in range(129, pmax + 1, 128):
      for (a, b, ea, eb) in fams(p):
          t0 = time.time()
          r2, r4 = atlas(a, b, ea, eb, maxpairs=2_000_000)
          out.write(json.dumps({'a': a, 'b': b, 'ea': ea, 'eb': eb, 'p': a * b, 'r2': sorted(r2), 'r4': sorted(r4)}) + '\n'); out.flush()
          print(p, a, b, ea, eb, len(r2), len(r4), f'{time.time()-t0:.1f}s', flush=True)
