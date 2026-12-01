"""Direct mod-256 GS on Z_865 (3460 = 4*865), words constant on orbits of a multiplier subgroup H; reuses independent2026 gs_orbit.run."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from gs_orbit import run
gens = [int(x) for x in sys.argv[1].split(',')]; sub = int(sys.argv[2]); tries = int(sys.argv[3])
seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
run(865, gens, sub, tries, seed=seed, logf=open(f'gs865_{sys.argv[1]}_s{seed}.log', 'a'))
