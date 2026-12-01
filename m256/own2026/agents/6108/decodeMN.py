import json,sys,numpy as np
mp=json.load(open(sys.argv[1])); sol=set()
for line in open(sys.argv[2]):
    if line.startswith('v'): sol|={int(v) for v in line.split()[1:] if int(v)>0}
t,x,y=mp['t'],mp['x'],mp['y']; M=np.zeros((t,t),dtype=int); N=np.zeros((t,t),dtype=int)
for i in range(t):
    for j in range(t):
        k=f'{i},{j}'; s=1 if mp['sg'][k] in sol else -1; tt=1 if mp['tau'][k] in sol else -1
        if mp['X'][k] in sol: M[i,j]=s; N[i,j]=tt
        elif mp['Z'][k] in sol: pass
        else: M[i,j]=2*s
G=M@M.T+43*(N@N.T); ok=bool(np.all((G-(44*x+4*y)*np.eye(t,dtype=int))%256==0) and np.all((N@N.T)%2==0) and np.array_equal(M@N.T,N@M.T))
print('exact separate', np.array_equal(M@M.T,(x+4*y)*np.eye(t,dtype=int)))
print(M);print(N);print('OK',ok)
if ok and len(sys.argv)>3: json.dump(dict(t=t,x=x,y=y,M=M.tolist(),N=N.tolist()),open(sys.argv[3],'w'))
