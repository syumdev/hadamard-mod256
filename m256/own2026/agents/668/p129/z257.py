# t=2 rank inflation at p=257 (s=156): two words on Z_257 constant on cyclotomic classes of index e,
# sums |r| in {1,127,129,255,257} (sign-fixable to r==1 mod 128, both same type parity), combined PAF == 102 mod 256.
import numpy as np, sys, json
p=257; g=3; e=int(sys.argv[1]); f=256//e
ind={pow(g,k,p):k for k in range(256)}
lab=np.zeros(p,int); lab[0]=e
for x in range(1,p): lab[x]=ind[x]%e
c=e+1; sizes=np.array([f]*e+[1])
reps=[pow(g,k,p) for k in range(e)]  # shift classes (=-1 in H since f even)
N=np.zeros((e,c,c),np.int64)
for k,u in enumerate(reps):
    for x in range(p): N[k,lab[x],lab[(x+u)%p]]+=1
ok=[1,127,129,255,257]
Ws=[];ids=[]
for st in range(0,2**c,1<<20):
    ar=np.arange(st,min(2**c,st+(1<<20)))
    W=(1-2*((ar[:,None]>>np.arange(c))&1)).astype(np.int64)
    r=W@sizes; k=np.isin(np.abs(r),ok); Ws.append(W[k]); ids.append(ar[k])
W=np.concatenate(Ws); ids=np.concatenate(ids); r=W@sizes
P=np.einsum('wa,kab,wb->wk',W,N,W); big=(np.abs(r)!=1).astype(int)
print("e",e,"words",len(W),flush=True)
d={}
for i in range(len(W)): d.setdefault((P[i]%256).tobytes()+bytes([big[i]]),[]).append(i)
hits=0
for i in range(len(W)):
    key=((102-P[i])%256).tobytes()+bytes([big[i]])
    for j in d.get(key,[]):
        if j>=i:
            hits+=1; print(json.dumps(dict(e=e,masks=[int(ids[i]),int(ids[j])],r=[int(r[i]),int(r[j])],P=(P[i]+P[j]).tolist())),flush=True)
print("hits",hits)
