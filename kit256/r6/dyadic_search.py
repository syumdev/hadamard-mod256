import pathlib
exec(open(pathlib.Path(__file__).parent/'patch_search.py').read().split('results={};patches=[]')[0])
old=json.load(open(BASE/'patch_candidates.json'));cl=json.load(open(BASE/'closure_certificates.json'));left=[n for n in orders if str(n) not in old and str(n) not in cl]
# Keep all masks until symmetry restriction; a nonsymmetric representative may share a signature with a symmetric one.
def allcatalog(a,b):
 C=np.stack([np.kron(table(a,i),table(b,j)) for i,j in it.product(range(3),repeat=2)]);w=np.diag(C[0]);D={};S={}
 neg=[3*(0 if i==0 else 3-i if a%4==3 else i)+(0 if j==0 else 3-j if b%4==3 else j) for i,j in it.product(range(3),repeat=2)]
 for m in range(512):
  v=1-2*((m>>np.arange(9))&1);r=int(v@w)%256
  if r not in (1,129):continue
  sig=tuple(int(x) for x in (v@C@v)[1:]%256);D.setdefault((r,sig),m)
  if all((m>>i&1)==(m>>neg[i]&1) for i in range(9)):S.setdefault((r,sig),m)
 return D,S
res={};patches=[]
for p in range(129,max(left)//4+1,128):
 for a in sp.divisors(p):
  b=p//a
  if a<3 or a>b or not power(a) or not power(b) or not all(sp.isprime(x) or x in (9,25,27) for x in (a,b)):continue
  D,S=allcatalog(a,b)
  for h in (2,4,8,16,32):
   t=2*h;delta=t*(p-1)
   if delta>=max(left):continue
   targets={n%256 for n in left if n>delta}
   for n in targets:
    found=False
    for (rv,sv),v in S.items():
     for (rz,sz),z in S.items():
      if rv!=rz:continue
      # match h*C_W to the required target
      need=tuple((t-n-(h-1)*x-y)%256 for x,y in zip(sv,sz))
      for (rw,sw),w in D.items():
       if tuple(h*x%256 for x in sw)!=need:continue
       patch=dict(p=p,a=a,b=b,t=t,h=h,residue=n,masks=[w,v,z],row_sums=[rw,rv,rz],kind='dyadic');patches.append(patch);found=True
       for N in left:
        s=N-delta
        if N%256==n and seed(s) and N not in res:
         res[N]=dict(N=N,s=s,seed=seed(s),**patch);print(res[N],flush=True)
       break
      if found:break
     if found:break
json.dump(res,open(BASE/'dyadic_candidates.json','w'),indent=2);json.dump(patches,open(BASE/'dyadic_catalog.json','w'),indent=2)
print('patches',len(patches),'candidates',len(res))
