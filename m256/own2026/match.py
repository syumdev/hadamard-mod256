import json, sympy as sp, glob
T=[668,716,1132,1388,1916,2092,2148,2284,2292,2636,3460,3732,4844,5732,6108,6644,9172,2884,4532,7828,10492]
OWN={892,1244,1676,1772,2092,3732,4532,7828}
def pp(q): return q>1 and len(sp.factorint(q))==1
def seed(s):
    if s>=4 and pp(s-1) and (s-1)%4==3: return 'PI'
    if s%2==0 and s//2-1>=5 and pp(s//2-1) and (s//2-1)%4==1: return 'PII'
    if s in OWN: return 'own'
    return None
avail={}
for f in ['resmap2.jsonl','resmap3.jsonl']:
    for l in open(f):
        r=json.loads(l)
        for fam,d in r['res'].items():
            t={'gs2':2,'gs4':4}.get(fam) or 2*int(fam[2:])
            for s in d: avail.setdefault((r['p'],fam,t,int(s)),(f,r))
for l in open('resmap.jsonl'):
    r=json.loads(l)
    for s in r['residues']: avail.setdefault((r['p'],'cdy%d'%r['h'],2*r['h'],int(s)),('resmap.jsonl',r))
for n in T:
    out=[]
    for (p,fam,t,res),src in avail.items():
        if res!=n%256: continue
        s=n-t*(p-1)
        if s<4: continue
        out.append((t,p,fam,s,seed(s)))
    out.sort()
    print(n, n%256, [o for o in out if o[4]] , '| noseed:', [(o[0],o[1],o[3]) for o in out if not o[4]][:6])
