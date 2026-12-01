from bordered_compressed import *
# C = [[A,B],[B^T,-A^T]], A zero diagonal symmetric, B binary; A,B group circulants
out={}
for N in [1788,3052,3292,3532,4076,5884,7148,7388,7628]:
 w=N//4
 for qs,es,c in parts(w,19):
  # all word autocorrelation residues; zero word symmetric is forced, but test any and verify symmetry
  _,Z,F,d=catalog(w,c)
  print('part',N,w,es,len(Z),len(F),flush=True)
  for sig,m in Z.items():
   target=bytes(-x%128 for x in sig)
   if target in F:
    a=1-2*((m>>np.maximum(c-1,0))&1);a[c==0]=0
    if not np.array_equal(a,a[(-np.arange(w))%w]):continue
    b=1-2*((F[target]>>np.maximum(c-1,0))&1);b[c==0]=1
    if not all((a@np.roll(a,j)+b@np.roll(b,j))%128==0 for j in range(1,w)):continue
    out[N]=dict(N=N,w=w,categories=c.tolist(),masks=[m,F[target]],qs=qs,es=es)
    print('FOUND',N,es,m,F[target],flush=True);json.dump(out,open(P/'conference_seed_candidates.json','w'),indent=2);break
  if N in out:break
