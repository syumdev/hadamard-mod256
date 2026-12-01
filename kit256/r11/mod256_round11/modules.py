import numpy as np,itertools as it,sympy as sp,json,pathlib
P=pathlib.Path(__file__).parent;p=65

def makecats(e,f):
 x=np.arange(p);ca=np.zeros(5,int);cb=np.zeros(13,int)
 for a,q,h in [(ca,5,e),(cb,13,f)]:
  g=int(sp.primitive_root(q));z=1
  for k in range(q-1):a[z]=1+k%h;z=z*g%q
 c=ca[x%5]*(f+1)+cb[x%13];rev=c[(-x)%p];keys=sorted(set(np.minimum(c,rev)));mp={v:i for i,v in enumerate(keys)};return np.array([mp[v] for v in np.minimum(c,rev)])
def gen(e,f):
 c=makecats(e,f);m=max(c)+1;w=np.bincount(c);bits=((np.arange(1<<m)[:,None]>>np.arange(m))&1).astype(np.int8);s=bits@w
 reps=np.array([next(i for i in range(p) if c[i]==j) for j in range(1,m)]);L={}
 def add(U,V):
  for a,b in it.product([1,-1],repeat=2):
   u=a*U;v=b*V;ws=[v+u,v-u,a*(2*U-1)];r=np.array([z.sum() for z in ws])
   if not np.all(np.isin(r%64,[1,63])):continue
   sg=np.where(r%64==1,1,-1);par=((r-sg)//64)%2
   cv=np.array([v@np.roll(v,int(j)) for j in reps]);cu=np.array([u@np.roll(u,int(j)) for j in reps]);cuv=np.array([v@np.roll(u,int(j)) for j in reps]);dv=v@v-cv;du=u@u-cu;dvu=v@u-cuv
   sig=bytes(((dv+5*du)%128).astype(np.uint8))+bytes((2*dvu%128).astype(np.uint8));pa=int(par[0]^par[2]);pb=int(par[1]^par[2]);L.setdefault((sig,pa,pb),(U.tolist(),V.tolist(),a,b,sg.tolist()))
 for u in [0,1,32,33,64,65]:
  for ub in bits[s==u]:
   U=ub[c].astype(np.int64);vs=bits[(bits@ub==0)] if u<=1 else None
   ks=[k for k in range(66-u) if (65-2*k)%64 in (1,63) and (65-2*u-2*k)%64 in (1,63)]
   for k in ks:
    if k>(65-u)//2:continue
    if k==0:add(U,1-U);continue
    if k==1:
     for j in range(m):
      if w[j]==1 and not ub[j]:add(U,1-U-2*(c==j))
     continue
    if vs is None:vs=bits[(bits@ub==0)]
    for vb in vs[vs@w==k]:add(U,1-U-2*vb[c])
 print('catalog',e,f,m,len(L),flush=True);return L

def solve(L,targets):
 keys=list(L);n=len(keys);d=len(keys[0][0])//2;arr=np.array([list(k[0]) for k in keys],dtype=np.int16);pars=np.array([k[1:] for k in keys]);out={}
 if n>3000:return out
 H={}
 for i in range(n):
  v=((arr[i]+arr[i:])%128).astype(np.uint8)
  for j,b in enumerate(v,i):
   key=(b.tobytes(),int(pars[i,0]^pars[j,0]),int(pars[i,1]^pars[j,1]));H.setdefault(key,(i,j))
 for r in targets:
  target=np.array([r-5]*d+[0]*d,np.int16)
  for (sig,pa,pb),(i,j) in H.items():
   want=bytes(((target-np.frombuffer(sig,np.uint8))%128).astype(np.uint8));hit=H.get((want,pa,pb))
   if hit:
    out[r]=[L[keys[k]] for k in [i,j,*hit]];print('FOUND',r,flush=True);break
 return out
if __name__=='__main__':
 out={}
 for e,f in it.product([1,2,4],[1,2,3,4,6,12]):
  m=max(makecats(e,f))+1
  if m>15:continue
  L=gen(e,f)
  if L:
   z=solve(L,[r for r in (117,125,109,101) if r not in out]);out.update(z);json.dump(out,open(P/'module_candidates.json','w'))
