import json, sys
from sympy import isprime
cat = json.load(open('../work/r6/patch_catalog.json'))
def paley(s):
    out=[]
    if isprime(s-1) and (s-1)%4==3: out.append(('I',s-1))
    if s%2==0 and isprime(s//2-1) and (s//2-1)%4==1: out.append(('II',s//2-1))
    return out
targets=[int(x) for x in sys.argv[1:]]
for N in targets:
    r=N%256; opts=[]
    for c in cat:
        if c['residue']!=r or c['r']!=1: continue
        s=N-c['t']*(c['p']-1)
        if s<4: continue
        for ty,q in paley(s): opts.append((c['t'],c['p'],c['a'],c['b'],tuple(c['masks']),s,ty,q))
    print(N,r,opts[:4])
