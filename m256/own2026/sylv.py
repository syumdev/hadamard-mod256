import numpy as np
from build_dyadic import skew
from paley49 import paley2_49
def normalize(H):
    H = H * H[:, :1]; H = H * H[:1, :]; return H
def is_sylvester(H):
    # Sylvester class iff some normalisation has rows closed under products; test all choices of
    # (row,col) as the normalising pair
    n = len(H)
    for i in range(n):
        for j in range(n):
            X = H * H[:, j:j+1]; X = X * X[i:i+1, :]
            rows = {tuple(r) for r in X}
            if all(tuple(np.array(a) * np.array(b)) in rows for a in rows for b in rows): return True
    return False
C, H = paley2_49()
I = [9, 46, 1, 6, 31, 2, 37, 0]; J = [5, 38, 33, 41, 11, 30, 24, 42]
R = [x for i in I for x in (i, 50 + i)]; S = [x for j in J for x in (j, 50 + j)]
B16 = H[np.ix_(R, S)]
print('skew16 sylvester', is_sylvester(skew(16)), 'B16 sylvester', is_sylvester(B16), 'skew8', is_sylvester(skew(8)), 'skew4', is_sylvester(skew(4)))
