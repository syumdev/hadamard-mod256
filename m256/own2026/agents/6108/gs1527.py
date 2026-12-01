"""Direct mod-256 GS on Z_1527 (6108 = 4*1527): four words constant on the orbits of a multiplier
subgroup H <= (Z/1527)^*, combined PAF == 0 mod 256 at every nonzero shift.  Same method as
agents/4844/gs1211.py (reuses independent2026 gs_orbit.run); no seed matrix, no kit data."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from gs_orbit import run
gens = [int(x) for x in sys.argv[1].split(',')]; sub = int(sys.argv[2]); tries = int(sys.argv[3])
seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
run(1527, gens, sub, tries, seed=seed, logf=open(f'gs1527_{sys.argv[1]}_s{seed}.log', 'a'))
