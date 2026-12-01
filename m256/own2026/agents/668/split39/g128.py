"""Orbit-word search, order-128 abelian group block of the split 167 = 39 + 128 (multigroup GS, M=256).
Target: combined PAF == 100 (mod 256) at every nonzero shift; word sums in an allowed set (rsets.py).
Groups: elementary abelian 2^7 realised as GF(128) or GF(8)xGF(16) (addition = XOR).
Usage: g128.py MODEL   (MODEL in frob128, s7x3, s7x5, s1x15, s7x1f ...)"""
import sys, json, itertools as it, numpy as np
from collections import defaultdict
def gfmul(a,b,poly,n):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>n: a^=poly
    return r
model=sys.argv[1]
els=list(range(128))
if model=="frob128":
    P=0b10000011  # x^7+x+1
    gens=[lambda x: gfmul(x,x,P,7)]
else:
    # GF(8) (x^3+x+1) in low 3 bits, GF(16) (x^4+x+1) in high 4 bits
    P8,P16=0b1011,0b10011
    def split(x): return x&7, x>>3
    def join(a,b): return a|(b<<3)
    def mul8(a,g): return gfmul(a,g,P8,3)
    def mul16(b,g): return gfmul(b,g,P16,4)
    a_ord,b_ord=int(model[1]),int(model[3:].rstrip('f'))
    # generator of order a_ord in GF(8)^*: 2 has order 7; generator of order b_ord in GF(16)^*: 2 has order 15
    ga=1
    if a_ord>1: ga=2
    gb={15:2,5:gfmul(gfmul(2,2,P16,4),2,P16,4),3:None,1:1}
    # element of order 3 in GF(16)^*: 2^5 ; order 5: 2^3
    def pw(g,k,mul):
        r=1
        for _ in range(k): r=mul(r,g)
        return r
    gb={15:2,5:pw(2,3,mul16),3:pw(2,5,mul16),1:1}[b_ord]
    gens=[]
    if a_ord>1: gens.append(lambda x: join(mul8(split(x)[0],ga),split(x)[1]))
    if b_ord>1: gens.append(lambda x: join(split(x)[0],mul16(split(x)[1],gb)))
    if model.endswith('f'):  # add Frobenius on both factors
        gens.append(lambda x: join(mul8(split(x)[0],split(x)[0]),mul16(split(x)[1],split(x)[1])))
def orbits():
    seen=set();O=[]
    for x in els:
        if x in seen: continue
        o={x};fr=[x]
        while fr:
            y=fr.pop()
            for g in gens:
                z=g(y)
                if z not in o:o.add(z);fr.append(z)
        seen|=o;O.append(sorted(o))
    return O
O=orbits(); c=len(O)
lab=np.zeros(128,int)
for i,o in enumerate(O): lab[o]=i
cls=[o for o in O if o[0]!=0]; reps=[o[0] for o in cls]
N=np.zeros((len(reps),c,c),np.int64)
for k,u in enumerate(reps):
    for x in els: N[k,lab[x],lab[x^u]]+=1
sizes=np.array([len(o) for o in O])
allowed=[tuple(t) for t in json.load(open("r2_allowed.json"))]
absets=defaultdict(list)
for t in allowed: absets[tuple(sorted(abs(x) for x in t))].append(t)
need=set(abs(x) for t in allowed for x in t)
print(model,"orbits",c,"classes",len(reps),"sizes",sorted(set(sizes.tolist())),flush=True)
ar=np.arange(2**c)
W=(1-2*((ar[:,None]>>np.arange(c))&1)).astype(np.int64)
r=W@sizes; keep=np.isin(np.abs(r),list(need)); W=W[keep]; r=r[keep]; ids=ar[keep]
# canonical sign: we only need |r|; keep words with r>=0 (negation is free in group 2)
pos=r>=0; W=W[pos]; r=r[pos]; ids=ids[pos]
P=np.einsum('wa,kab,wb->wk',W,N,W)
byr=defaultdict(list)
for i,x in enumerate(r): byr[int(x)].append(i)
print("words",len(W),{k:len(v) for k,v in sorted(byr.items())},flush=True)
tgt=100; hits=0; out=open(f"hits_{model}.jsonl","w")
for ab in sorted(absets):
    if any(len(byr.get(x,[]))==0 for x in ab): continue
    a,b,cc,d=ab
    La,Lb,Lc,Ld=[np.array(byr[x]) for x in ab]
    n1=len(La)*len(Lb); n2=len(Lc)*len(Ld)
    if n1*1.0*max(1,n2)>0 and min(n1,n2)>3e7: print("skip",ab,n1,n2); continue
    S1=(P[La][:,None,:]+P[Lb][None,:,:]).reshape(-1,len(reps))%256
    S2=(tgt-(P[Lc][:,None,:]+P[Ld][None,:,:]))%256; S2=S2.reshape(-1,len(reps))
    k1=np.ascontiguousarray(S1.astype(np.uint8)).view(np.dtype((np.void,len(reps))))[:,0]
    k2=np.ascontiguousarray(S2.astype(np.uint8)).view(np.dtype((np.void,len(reps))))[:,0]
    common=np.intersect1d(k1,k2)
    if len(common):
        for key in common[:5]:
            i=np.nonzero(k1==key)[0][0]; j=np.nonzero(k2==key)[0][0]
            q=[La[i//len(Lb)],Lb[i%len(Lb)],Lc[j//len(Ld)],Ld[j%len(Ld)]]
            out.write(json.dumps(dict(model=model,r=list(ab),masks=[int(ids[x]) for x in q]))+"\n"); out.flush()
        hits+=len(common); print("HIT",ab,len(common),flush=True)
print("total hits",hits)
