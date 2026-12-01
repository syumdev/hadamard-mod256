import json,sys,numpy as np
mp=json.load(open(sys.argv[1])); sol=set()
for line in open(sys.argv[2]):
    if line.startswith('v'): sol|={int(v) for v in line.split()[1:] if int(v)>0}
t=mp['t']; N=np.array(mp['N']); M=np.zeros((t,t),dtype=int)
for i in range(t):
    for j in range(t):
        s=1 if mp['sig'][f'{i},{j}'] in sol else -1; zz=mp['z'][f'{i},{j}']
        M[i,j]=s if N[i,j] else (0 if zz in sol else 2*s)
y=mp['y']; x=int((N[0]!=0).sum())
print(M); print('MMt ok',np.array_equal(M@M.T,(x+4*y)*np.eye(t,dtype=int)),'amic',np.array_equal(M@N.T,N@M.T))
if len(sys.argv)>3: json.dump(dict(M=M.tolist(),N=N.tolist()),open(sys.argv[3],'w'))
