import gzip,collections,itertools, sympy as sp,json,pathlib
ROOT=pathlib.Path(__file__).parent
R=[2876,3004]
D=collections.defaultdict(dict)
def canon(k):return min(tuple(sorted((x+c)%128 for x in k)) for c in [0,32,64,96])
for line in gzip.open(ROOT/'prior_pair_catalog.txt.gz','rt'):
 a=line.split();m,n=int(a[0]),int(a[2]);
 if n not in {x%256 for x in R}:continue
 if m>max(x//4 for x in R):continue
 r=list(map(int,a[7:11]));mask=list(map(int,a[3:7]));desc=a[1]
 for s in itertools.product([1,-1],repeat=4):
  k=[(m-x*y)//2%128 for x,y in zip(r,s)]
  if (sum(k)-n//4)%64:continue
  key=canon(k);D[n,key][m]=dict(m=m,desc=desc,masks=mask,signs=s,k=k)
# singleton groups cannot have sum k congruent target L mod64 unless L mod64 <=4
out=[]
for N in R:
 L=N//4;n=N%256;ct=0
 for (n0,key),sizes in D.items():
  if n0!=n:continue
  reach={0:[]}
  for x in range(1,L):
   for m in sizes:
    if x-m in reach:reach[x]=reach[x-m]+[m];break
  for m in sp.primerange(3,L):
   if L-m not in reach or len(reach[L-m])<2:continue
   for e in sp.divisors(m-1):
    if e<14 or e>30 or e%2 or ((m-1)//e)%2==0:continue
    h=(m-1)//e;possible={h*k%128 for k in range(e+1)}|{(m-h*k)%128 for k in range(e+1)}
    for c in [0,32,64,96]:
     t=tuple(sorted((x+c)%128 for x in key))
     if not set(t)<=possible:continue
     out.append(dict(N=N,m=m,e=e,target=t,low=[sizes[z] for z in reach[L-m]]));ct+=1
 print(N,'targets',ct,flush=True)
json.dump(out,open(ROOT/'local_targets.json','w'),indent=2)
for a in out[:30]:print(a['N'],a['m'],a['e'],a['target'],[x['m'] for x in a['low']])
