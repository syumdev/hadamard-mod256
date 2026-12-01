"""Own code: rank-4 GS patch (Lean rank4_of_hadamard) on G = Z_129 = F_3 x F_43 (CRT), words constant on
orbits of a multiplier subgroup H <= (Z/129)^*, word sums == 1 (mod 256), combined PAF == T (mod 256)
at every nonzero shift.  Exhaustive 4-sum (four1).  Usage: rank4_129.py T gens"""
import sys, json, subprocess, numpy as np
T=int(sys.argv[1])%256; gens=[int(x) for x in sys.argv[2].split(',')]; n=int(sys.argv[3]) if len(sys.argv)>3 else 129
H={1}; fr=[1]
while fr:
    x=fr.pop()
    for g in gens:
        y=x*g%n
        if y not in H: H.add(y); fr.append(y)
Hn=H|{(n-h)%n for h in H}
cat=-np.ones(n,dtype=np.int64); c=0
for e in range(n):
    if cat[e]<0:
        for h in H: cat[e*h%n]=c
        c+=1
reps=[]; seen=set()
for e in range(1,n):
    if e in seen: continue
    seen|={e*h%n for h in Hn}; reps.append(e)
idx=np.arange(n)
N=np.zeros((len(reps),c,c),dtype=np.int64)
for r,u in enumerate(reps): np.add.at(N[r],(cat,cat[(idx+u)%n]),1)
sz=np.bincount(cat,minlength=c)
d={}
for s0 in range(0,1<<c,1<<16):
    m=np.arange(s0,min(1<<c,s0+(1<<16)),dtype=np.int64)
    V=1-2*((m[:,None]>>np.arange(c)[None,:])&1)
    sel=np.where((V@sz)%256==1)[0]
    if not len(sel): continue
    P=np.einsum('mi,rij,mj->mr',V[sel],N,V[sel])
    for j,row in zip(m[sel],P): d.setdefault(tuple(int(v) for v in row),int(j))
vecs=list(d); print(f'|H|={len(H)} -1inH={(n-1) in H} cats={c} classes={len(reps)} vecs={len(vecs)}',flush=True)
if vecs and c<=26:
    A=np.array(vecs,dtype=np.int32); fn=f'four_cyc_{n}_{len(H)}.bin'
    with open(fn,'wb') as f: np.array([len(vecs),A.shape[1],T],dtype=np.int32).tofile(f); A.tofile(f)
    out=subprocess.run(['./four1',fn,'1'],capture_output=True,text=True); print(out.stderr.strip(),flush=True)
    if out.stdout.strip():
        q=[int(x) for x in out.stdout.split()[:4]]; ms=[d[vecs[i]] for i in q]
        ws=[1-2*((mm>>cat)&1) for mm in ms]
        tot=sum(np.array([int(w@w[(idx+u)%n]) for u in range(n)]) for w in ws)
        assert tot[0]==4*n and all((tot[u]-T)%256==0 for u in range(1,n))
        json.dump(dict(group=f'Z{n}',T=T,H=sorted(H),masks=ms,sums=[int(w.sum()) for w in ws],
            words=[''.join('+' if v>0 else '-' for v in w) for w in ws]),open(f'rank4_cyc{n}_T{T}_H{len(H)}.json','w'))
        print('FOUND',[int(w.sum()) for w in ws])
