import pathlib
exec(open(pathlib.Path(__file__).parent/'patch_search.py').read().split('results={};patches=[]')[0])
covered=set(map(int,json.load(open(BASE/'patch_candidates.json'))))|set(map(int,json.load(open(BASE/'closure_certificates.json'))))|set(map(int,json.load(open(BASE/'dyadic_verified.json'))))|{6332,12476}
left=[n for n in orders if n not in covered];res={};patches=[]
for p in range(129,max(left)//4+1,128):
 for a in sp.divisors(p):
  b=p//a
  if a<3 or a>b or not power(a) or not power(b) or not all(sp.isprime(x) or x in (9,25,27) for x in (a,b)):continue
  D=catalogs(a,b,128); W={r:{s:m for (rr,s),m in D.items() if rr==r} for r in [1,129]}
  P={r:{tuple((x+y)%256 for x,y in zip(s,z)):[m,k] for (s,m),(z,k) in it.combinations_with_replacement(W[r].items(),2)} for r in [1,129]}
  for n in set(N%256 for N in left if N>4*(p-1)):
   for s,m in P[1].items():
    z=tuple((4-n-x)%256 for x in s)
    if z in P[129]:
     rec=dict(p=p,a=a,b=b,t=4,residue=n,masks=m+P[129][z],row_sums=[1,1,129,129],kind='mixed');patches.append(rec)
     for N in left:
      s=N-4*(p-1)
      if N%256==n and seed(s) and N not in res:res[N]=dict(N=N,s=s,seed=seed(s),**rec);print(res[N],flush=True)
     break
json.dump(res,open(BASE/'mixed_candidates.json','w'),indent=2);json.dump(patches,open(BASE/'mixed_catalog.json','w'),indent=2);print(len(res),len(patches))
