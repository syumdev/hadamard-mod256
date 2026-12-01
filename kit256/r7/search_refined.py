import numpy as np,sympy as sp,itertools as it,json
left=json.load(open('prior_remaining_orders.json'))
def seed(n):
 if n>=4 and sp.isprime(n-1):return ['I',n-1]
 if n>=4 and sp.isprime(n//2-1):return ['II',n//2-1]
 return None
def table(q,e):
 g=int(sp.primitive_root(q));c=np.zeros(q,dtype=np.int32);x=1
 for i in range(q-1):c[x]=i%e+1;x=x*g%q
 reps=[0]+[int(np.flatnonzero(c==i)[0]) for i in range(1,e+1)];C=np.array([np.bincount((e+1)*c+np.roll(c,-t),minlength=(e+1)**2).reshape(e+1,e+1) for t in reps],dtype=np.int32)
 return C,c,[int(c[-t%q]) for t in reps],g

def search(a,b,e,f,targets):
 X,ca,na,ga=table(a,e);Y,cb,nb,gb=table(b,f);k=(e+1)*(f+1);p=a*b
 neg=np.array([(f+1)*na[i]+nb[j] for i,j in it.product(range(e+1),range(f+1))]);reps=[i for i in range(1,k) if i<=neg[i]]
 T=np.stack([np.kron(X[i//(f+1)],Y[i%(f+1)]) for i in reps]);weights=np.kron(np.bincount(ca),np.bincount(cb));ids=np.arange(k,dtype=np.uint32);D={1:{},129:{}};S={1:{},129:{}}
 for st in range(0,1<<(k-1),32768):
  m=np.arange(st,min(st+32768,1<<(k-1)),dtype=np.uint32)*2;bits=((m[:,None]>>ids)&1).astype(np.int32);r=(p-2*(bits@weights))%256;sel=(r%128==1)|(r%128==127)
  if not sel.any():continue
  bits=bits[sel];r=r[sel];m=m[sel];flip=r%128==127;m[flip]^=(1<<k)-1;bits[flip]=1-bits[flip];r[flip]=(-r[flip])%256;w=1-2*bits
  corr=((np.einsum('bi,tij,bj->bt',w,T,w,optimize=True)-p)//4%64).astype(np.uint8);sym=np.all(bits==bits[:,neg],axis=1)
  for i in range(len(m)):
   sig=corr[i].tobytes();rr=int(r[i]);D[rr].setdefault(sig,int(m[i]));
   if sym[i]:S[rr].setdefault(sig,int(m[i]))
 print('CAT',p,a,b,e,f,len(reps),[len(d) for d in D.values()],[len(d) for d in S.values()],flush=True)
 for t,n,s in targets:
  target=((t-n-t*p)//4)%64;sol=None
  if t==2:
   for rr,d in D.items():
    for u,m in d.items():
     v=bytes((target-x)%64 for x in u)
     if v in d:sol=([m,d[v]],[rr,rr],'gs');break
    if sol:break
  if t in (4,8):
   h=t//2;W={bytes(h*x%64 for x in u):(m,rr) for rr,d in D.items() for u,m in d.items()}
   for rr,d in S.items():
    for u,v in d.items():
     need=[(target-(h-1)*x)%64 for x in u]
     for z,mask in d.items():
      key=bytes((x-y)%64 for x,y in zip(need,z))
      if key in W:
       w,rw=W[key];sol=([w,v,mask],[rw,rr,rr],'dyadic');break
     if sol:break
    if sol:break
  if sol:
   out=dict(N=n,s=s,seed=seed(s),p=p,a=a,b=b,e=e,f=f,g=[ga,gb],t=t,masks=sol[0],row_sums=sol[1],kind=sol[2]);print('FOUND',out,flush=True);open('refined.jsonl','a').write(json.dumps(out)+'\n');left.remove(n) if n in left else None
for p in range(129,max(left)//2+1,128):
 targets=[(t,n,n-t*(p-1)) for n in left[:] for t in (2,4,8) if seed(n-t*(p-1))]
 if not targets:continue
 for a in sp.divisors(p):
  b=p//a
  if a<3 or a>b or not sp.isprime(a) or not sp.isprime(b):continue
  opts=[(e,f) for e in sp.divisors(a-1) for f in sp.divisors(b-1) if 2<=e<=8 and 2<=f<=8 and 9<(e+1)*(f+1)<=21]
  for e,f in opts:search(a,b,e,f,[x for x in targets if x[1] in left])
