import json,numpy as np
from prior_multigroup_verify import check,build
n=2876;g=[dict(m=411,count=1,desc='3,2,137,2',masks=[510,163,17,73]),dict(m=77,count=4,desc='7,2,11,2',masks=[486,416,121,292])]
H=build(n,check(n,g,128));edges=json.load(open('bad_matching.json'));used=set()
for a,b in edges:
 if a==b or a in used or b in used or not(0<=a<n and 0<=b<n):raise ValueError('not matching')
 used.update([a,b]);dot=int(np.sum(H[a].astype(np.int64)*H[b].astype(np.int64)))
 if dot%256!=128:raise ValueError((a,b,dot))
print('EXACT MATCHING PASS',len(edges))
