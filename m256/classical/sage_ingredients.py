"""Run with the Sage venv python. Dumps SMALL untrusted ingredients as JSON (verified later by cw.py):
  T-sequences of length t (Sage T_sequences_smallcases; t = 67 from Sage's Cooper-Wallis db [Saw1985]),
  Williamson-type quadruples of order w (Sage williamson_type_quadruples_smallcases, circulant rows).
Usage: sage_python sage_ingredients.py T t OUT.json | W w OUT.json
"""
import json
import sys

sys.path.pop(0)  # this directory has modules whose names clash with Sage imports
from sage.all__sagemath_combinat import *  # noqa: F401,F403  (avoids a lazy-import cycle in t_sequences)

kind, k, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
if kind == "T":
    if k == 67:
        import inspect
        from sage.combinat.matrices import hadamard_matrix as hm
        src = inspect.getsource(hm.hadamard_matrix_cooper_wallis_smallcases)
        i = src.index("67: (")
        j = src.index(")\n    }", i)
        seqs = eval(src[i + 4:j + 1])
        rows = [list(map(int, s)) for s in seqs]
        prov = "Sage hadamard_matrix_cooper_wallis_smallcases db[67] (Sawade 1985 T-matrices)"
    else:
        from sage.combinat.t_sequences import T_sequences_smallcases
        rows = [[int(x) for x in s] for s in T_sequences_smallcases(k, check=True)]
        prov = "Sage T_sequences_smallcases"
elif kind == "W":
    from sage.combinat.matrices.hadamard_matrix import williamson_type_quadruples_smallcases
    rows = [[int(x) for x in v] for v in williamson_type_quadruples_smallcases(k)]
    prov = "Sage williamson_type_quadruples_smallcases (circulant first rows)"
else:
    raise SystemExit("kind must be T or W")
json.dump({"kind": kind, "order": k, "rows": rows, "provenance": prov}, open(out, "w"))
