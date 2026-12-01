import sys, os, json
from gs_orbit import run
jobs = [tuple(int(x) for x in j.split(':')) for j in sys.argv[1].split(',')]
for L, g, sub, tries in jobs:
    if os.path.exists(f'gs_orbit_{4*L}.json'): continue
    r = run(L, [g], sub, tries, logf=open(f'logs/gs_orbit_{4*L}.log', 'a'))
