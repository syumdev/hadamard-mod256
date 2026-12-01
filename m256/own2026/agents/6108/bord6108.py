"""Mod-256 bordered GS for n = 6108 = 4 + 4*1526 over G = Z_2 x Z_763 (index x1*763+x2),
words constant on orbits of a multiplier subgroup H <= (Z/763)^* (acting on 2nd coordinate).
Lean target L4Check.checkBord 6108 2 763: sum_i PAF_i(u) == -4 (mod 256) for u != 0,
word sums == (2,0,0,0) (mod 256).  Exhaustive over all orbit assignments (distinct-vector MITM).
Usage: python3 bord6108.py g1[,g2,...]   (generators of H).  No external data is read."""
import sys, json, math, numpy as np, time
L=763; T=2; n=T*L
gens=[int(x) for x in sys.argv[1].split(',')]
def gen(gs):
    S={1};f=[1]
    while f:
        x=f.pop()
        for g in gs:
            y=x*g%L
            if y not in S: S.add(y); f.append(y)
    return sorted(S)
H=gen(gens)
cat=-np.ones(n,dtype=np.int64); c=0
for e in range(T):
    for x in range(L):
        if cat[e*L+x]<0:
            for h in H: cat[e*L+x*h%L]=c
            c+=1
sizes=np.bincount(cat)
Hm=set(H)|{L-h for h in H}
seen=set(); reps=[]
for e in range(T):
    for x in range(L):
        if (e,x)==(0,0) or (e,x) in seen: continue
        reps.append(e*L+x); seen|={(e,x*h%L) for h in Hm}
R=len(reps)
idx=np.arange(n); e_=idx//L; x_=idx%L
def shift(u): return ((e_+u//L)%T)*L+(x_+u%L)%L
Ns=np.zeros((R,c,c),dtype=np.int64)
for k,u in enumerate(reps): np.add.at(Ns[k],(cat,cat[shift(u)]),1)
print(f'|H|={len(H)} -1inH={(L-1) in H} cats={c} classes={R} sizes={sorted(set(sizes.tolist()))}',flush=True)
t0=time.time()
masks=np.arange(1<<c,dtype=np.int64)
Nf=Ns.reshape(R,-1).T
P=np.zeros((len(masks),R),dtype=np.int64); RS=np.zeros(len(masks),dtype=np.int64)
ch=1<<14
for s in range(0,len(masks),ch):
    m=masks[s:s+ch]; V=1-2*((m[:,None]>>np.arange(c)[None,:])&1)
    VV=(V[:,:,None]*V[:,None,:]).reshape(len(m),-1)
    P[s:s+len(m)]=(VV@Nf)%256; RS[s:s+len(m)]=V@sizes
print('pafs',round(time.time()-t0),flush=True)
L0=np.flatnonzero((RS-2)%256==0); L1=np.flatnonzero(RS%256==0)
print('rs=2:',len(L0),'rs=0:',len(L1),flush=True)
enc=lambda V:(V*(256**np.arange(R,dtype=object))).sum(1) if R>7 else (V*(256**np.arange(R))).sum(1)
def key(V): return [bytes(r) for r in (V%256).astype(np.uint8)]
U1,i1=np.unique(P[L1],axis=0,return_index=True); U0,i0=np.unique(P[L0],axis=0,return_index=True)
print('distinct L1',len(U1),'L0',len(U0),flush=True)
S2={}
for a in range(len(U1)):
    for b,k in zip(range(a,len(U1)),key(U1[a][None]+U1[a:])): S2.setdefault(k,(a,b))
print('pair keys',len(S2),round(time.time()-t0),flush=True)
sol=None
for a in range(len(U0)):
    for b,k in zip(range(len(U1)),key(-4-U0[a][None]-U1)):
        if k in S2: sol=(a,b)+S2[k]; break
    if sol: break
print('solution',sol,flush=True)
if sol:
    ms=[int(L0[i0[sol[0]]]),int(L1[i1[sol[1]]]),int(L1[i1[sol[2]]]),int(L1[i1[sol[3]]])]
    ws=[1-2*((m>>cat)&1) for m in ms]
    if (ws[0].sum()-2)%256: ws[0]=-ws[0]
    tot=np.zeros(n,dtype=np.int64)
    for w in ws:
        for u in range(n): tot[u]+=int(w@w[shift(u)])
    assert tot[0]==4*n and np.all((tot[1:]+4)%256==0)
    assert [int(w.sum())%256 for w in ws]==[2,0,0,0]
    json.dump(dict(n=6108,t=T,s=L,H=H,H_gens=gens,masks=ms,words=[''.join('+' if v>0 else '-' for v in w) for w in ws],
        word_sums=[int(w.sum()) for w in ws],totals=sorted(set(int(x) for x in tot[1:]))),open(f'bord_{sys.argv[1]}.json','w'),indent=1)
    print('WROTE',f'bord_{sys.argv[1]}.json',sorted(set(int(x) for x in tot[1:])))
