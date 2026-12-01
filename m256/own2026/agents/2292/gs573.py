"""Direct mod-256 GS on Z_573 (2292 = 4*573): four words constant on orbits of an odd-order
multiplier subgroup H <= (Z/573)^*, combined PAF == 0 mod 256 at every nonzero shift.
Reuses independent2026 search code (gs_orbit.run); no seed matrix, no kit data."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from gs_orbit import run
gens = [int(x) for x in sys.argv[1].split(',')]; sub = int(sys.argv[2]); tries = int(sys.argv[3])
seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
run(573, gens, sub, tries, seed=seed, logf=open(f'gs573_{sys.argv[1]}_s{seed}.log', 'a'))
