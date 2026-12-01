import json,sys,numpy as np
mp=json.load(open(sys.argv[1])); sol=set()
for line in open(sys.argv[2]):
    if line.startswith('v'): sol|={int(v) for v in line.split()[1:] if int(v)>0}
K=np.array(mp['K']); N=np.array(mp['N']); t=len(K); E=np.zeros((t,t),dtype=int)
for k,v in mp['e'].items():
    if v in sol: i,j=map(int,k.split(',')); E[i,j]=1 if mp['sg'][k] in sol else -1
M=K+2*E; x=int((N[0]!=0).sum()); g=M@M.T
ok=np.array_equal(g,g[0,0]*np.eye(t,dtype=int)) and np.array_equal(M@N.T,N@M.T) and np.array_equal(N@N.T,x*np.eye(t,dtype=int))
cnt=[int((np.abs(M[0])==v).sum()) for v in (0,1,2)]
print('OK',ok,'MM^T diag',g[0,0],'row counts (0,1,2)',cnt)
if ok and len(sys.argv)>3: json.dump(dict(t=t,x=x,y=cnt[2],M=M.tolist(),N=N.tolist()),open(sys.argv[3],'w'))
