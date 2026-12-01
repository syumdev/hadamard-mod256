"""Direct mod-256 GS on Z_571 (2284 = 4*571) via independent2026 orbit search code."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
mode = sys.argv[1]; gens = [int(x) for x in sys.argv[2].split(',')]
if mode == 'exh':
    from gs_exh import run; run(571, gens, logf=open(f'logs/gs571_exh_{sys.argv[2]}.log', 'a'))
else:
    from gs_orbit import run
    sub = int(sys.argv[3]); tries = int(sys.argv[4]); seed = int(sys.argv[5])
    run(571, gens, sub, tries, seed=seed, logf=open(f'logs/gs571_{sys.argv[2]}_s{seed}.log', 'a'))
