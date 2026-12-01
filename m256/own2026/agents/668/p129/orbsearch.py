"""Exhaustive orbit-word search for rank-t inflation at p=129 (G=Z_129) towards n=668.
t=4,s=156: target combined PAF == 104 (mod 256) at all u!=0;  t=2,s=412: target 102.
Word sums |r| in {1,127,129} (sign fixed afterwards), even count of |r| in {127,129}.
Usage: orbsearch.py maxc"""
import sys, math, numpy as np, itertools as it, json
m=129
U=[x for x in range(1,m) if math.gcd(x,m)==1]
def gen(gs):
    H={1};fr=[1]
    while fr:
        y=fr.pop()
        for g in gs:
            z=y*g%m
            if z not in H:H.add(z);fr.append(z)
    return frozenset(H)
subs={gen([a,b]) for a in U for b in U}
maxc=int(sys.argv[1])
def orbits(H):
    seen=set();o=[]
    for x in range(m):
        if x in seen: continue
        s={x*h%m for h in H};seen|=s;o.append(sorted(s))
    return o
out=open(f"res_c{maxc}.jsonl","w")
for H in sorted(subs,key=len):
    O=orbits(H); c=len(O)
    if c>maxc or c<=12: continue
    lab=np.zeros(m,int)
    for i,o in enumerate(O): lab[o]=i
    cls=orbits(gen(list(H)+[m-1])); cls=[k for k in cls if k[0]!=0]
    reps=[k[0] for k in cls]; wts=[len(k) for k in cls]
    N=np.zeros((len(reps),c,c),np.int64)
    for k,u in enumerate(reps):
        for x in range(m): N[k,lab[x],lab[(x+u)%m]]+=1
    sizes=np.array([len(o) for o in O])
    Ws=[];rs=[];ids=[]
    for st in range(0,2**c,1<<20):
        ar=np.arange(st,min(2**c,st+(1<<20)))
        Wc=(1-2*((ar[:,None]>>np.arange(c))&1)).astype(np.int8)
        rc=Wc.astype(np.int64)@sizes
        k=np.isin(np.abs(rc),[1,127,129])
        Ws.append(Wc[k]);rs.append(rc[k]);ids.append(ar[k])
    W=np.concatenate(Ws).astype(np.int64);r=np.concatenate(rs);idx=np.concatenate(ids)
    P=np.einsum('wa,kab,wb->wk',W,N,W)   # PAF per class
    big=(np.abs(r)!=1).astype(int)
    print(f"|H|={len(H)} c={c} classes={len(reps)} words={len(W)}",flush=True)
    for t,tgt in ((2,102),(4,104)):
        Pm=P%256
        if t==2:
            d={}
            for i in range(len(W)): d.setdefault((tuple(Pm[i]),big[i]),[]).append(i)
            hits=0
            for i in range(len(W)):
                key=(tuple((tgt-Pm[i])%256),big[i])
                for j in d.get(key,[]):
                    if j>=i: hits+=1; out.write(json.dumps(dict(t=2,H=sorted(H),masks=[int(idx[i]),int(idx[j])],r=[int(r[i]),int(r[j])]))+"\n")
            print(f"  t=2 hits {hits}",flush=True)
        else:
            # pairs keyed by (PAF sum mod 256, parity of big count)
            n=len(W)
            if n*n>4e8: print("  t=4 skipped, pairs",n*n); continue
            ii,jj=np.triu_indices(n)
            S=(Pm[ii]+Pm[jj])%256; b=(big[ii]+big[jj])%2
            keys={}
            for q in range(len(ii)): keys.setdefault((S[q].tobytes(),b[q]),[]).append(q)
            hits=0
            for q in range(len(ii)):
                k2=((((tgt-S[q])%256).astype(S.dtype)).tobytes(),b[q])
                for q2 in keys.get(k2,[]):
                    if q2>=q:
                        hits+=1
                        if hits<=20: out.write(json.dumps(dict(t=4,H=sorted(H),masks=[int(idx[ii[q]]),int(idx[jj[q]]),int(idx[ii[q2]]),int(idx[jj[q2]])]))+"\n")
            print(f"  t=4 hits {hits}",flush=True)
    out.flush()
