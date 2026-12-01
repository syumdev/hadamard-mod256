"""Own code: rank-4 GS patch (Lean rank4_of_hadamard) on G = Z_3^3 x Z_19 (|G| = 513), words constant on
orbits of an odd-order group H of automorphisms (A, b): (x, y) -> (A x, b y), A in GL(3,3), b in F_19^*.
Word sums == 1 (mod 256), combined PAF == T (mod 256) at nonzero shifts.  Exhaustive over all orbit
assignments, 4-sum by four1.  Element index a*19 + y, a = x0 + 3 x1 + 9 x2 (same layout as agents/2636).
Usage: rank4_gl.py T name   (name selects a generator set below)"""
import sys, json, subprocess, numpy as np, itertools as it, time
T=int(sys.argv[1])%256; name=sys.argv[2]
I3=np.eye(3,dtype=int)
U1=np.array([[1,1,0],[0,1,0],[0,0,1]]); U2=np.array([[1,0,0],[0,1,1],[0,0,1]]); U3=np.array([[1,0,1],[0,1,0],[0,0,1]])
C=np.array([[0,0,-1],[1,0,1],[0,1,0]])%3   # companion of z^3 - z + 1 (Singer, order 26); C^2 order 13
C2=(C@C)%3
J=np.array([[1,1,0],[0,1,1],[0,0,1]])     # regular unipotent (order 3? check) 
GENS={
 'U27xB9':[(U1,1),(U2,1),(I3,4)],
 'U27xB3':[(U1,1),(U2,1),(I3,7)],
 'U9axB9':[(U1,1),(U3,1),(I3,4)],
 'U9bxB9':[(U2,1),(U3,1),(I3,4)],
 'J3xB9':[(J,1),(I3,4)],
 'U1xB9':[(U1,1),(I3,4)],
 'S13xB3':[(C2,1),(I3,7)],
 'U27diagB9':[(U1,4),(U2,1)],
 'U27xdiag':[(U1,7),(U2,1),(I3,4)],
}
gens=GENS[name]
n=513
def code(x): return int(x[0]+3*x[1]+9*x[2])
X=np.array([[a%3,a//3%3,a//9] for a in range(27)])
def act(g,i):
    A,b=g; a,y=divmod(i,19); return code(A@X[a]%3)*19+(b*y)%19
cat=-np.ones(n,dtype=np.int64); c=0
for i in range(n):
    if cat[i]<0:
        orb={i}; fr=[i]
        while fr:
            j=fr.pop()
            for g in gens:
                k=act(g,j)
                if k not in orb: orb.add(k); fr.append(k)
        for k in orb: cat[k]=c
        c+=1
neg=lambda i: code((-X[i//19])%3)*19+(-(i%19))%19
reps=[]; seen=set()
for i in range(1,n):
    if i in seen: continue
    seen|={j for j in range(n) if cat[j]==cat[i]}|{neg(j) for j in range(n) if cat[j]==cat[i]}
    reps.append(i)
ADD=np.array([[code((X[i//19]+X[u//19])%3)*19+(i%19+u%19)%19 for u in range(n)] for i in range(n)])
N=np.zeros((len(reps),c,c),dtype=np.int64)
for r,u in enumerate(reps): np.add.at(N[r],(cat,cat[ADD[:,u]]),1)
sz=np.bincount(cat,minlength=c)
print(f'{name}: orbits={c} classes={len(reps)} sizes={sorted(set(sz.tolist()))}',flush=True)
if c>30: sys.exit()
t0=time.time(); d={}
Nf=N.reshape(len(reps),-1).T
for s0 in range(0,1<<c,1<<16):
    m=np.arange(s0,min(1<<c,s0+(1<<16)),dtype=np.int64)
    V=1-2*((m[:,None]>>np.arange(c)[None,:])&1)
    sel=np.where((V@sz)%256==1)[0]
    if not len(sel): continue
    V=V[sel]; P=((V[:,:,None]*V[:,None,:]).reshape(len(sel),-1)@Nf)%256
    for j,row in zip(m[sel],P): d.setdefault(row.tobytes(),int(j))
vecs=list(d); print(f' vecs={len(vecs)} {time.time()-t0:.0f}s',flush=True)
if not vecs: sys.exit()
A=np.array([np.frombuffer(v,dtype=np.int64) for v in vecs],dtype=np.int32); fn=f'four_gl_{name}.bin'
with open(fn,'wb') as f: np.array([len(vecs),A.shape[1],T],dtype=np.int32).tofile(f); A.tofile(f)
out=subprocess.run(['./four1',fn,'1'],capture_output=True,text=True); print(' ',out.stderr.strip(),flush=True)
if out.stdout.strip():
    q=[int(x) for x in out.stdout.split()[:4]]; ms=[d[vecs[i]] for i in q]
    ws=[1-2*((mm>>cat)&1) for mm in ms]
    tot=sum(np.array([int(w@w[ADD[:,u]]) for u in range(n)]) for w in ws)
    assert tot[0]==4*n and all((tot[u]-T)%256==0 for u in range(1,n)) and all(int(w.sum())%256==1 for w in ws)
    json.dump(dict(group='Z3^3xZ19',T=T,H=name,gens=[(g[0].tolist(),g[1]) for g in gens],masks=ms,cat=cat.tolist(),
        sums=[int(w.sum()) for w in ws],words=[''.join('+' if v>0 else '-' for v in w) for w in ws]),open(f'rank4gl_T{T}_{name}.json','w'))
    print('FOUND',[int(w.sum()) for w in ws],flush=True)
