import sys, numpy as np
from search import *
RES=[156,204,124,108,220,140,236]
G=Group([257])
for e in [2,4,8,16]:
    cat=cyclotomic_cats(257,e)
    found,_=search(G,cat,RES,ranks=(2,4) if e<=8 else (2,),label=f'F257 e={e}')
    print(e, found, flush=True)
