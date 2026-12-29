"""Computation 8.3: Psi_(d-1) and Psi_(d-2) for random polytopes with small integer coordinates.
The convex hulls are computed in floating-point arithmetic (needs numpy and scipy).
Usage: python3 random_search.py dimension number_of_polytopes seed largest_coordinate largest_number_of_points"""
import sys
import numpy as np
from scipy.spatial import ConvexHull, QhullError

d, N, seed, top, nmax = map(int, sys.argv[1:6])
rng = np.random.default_rng(seed); count = zeros = 0
while count < N:
    X = np.unique(rng.integers(0, top + 1, size=(rng.integers(d + 2, nmax + 1), d)), axis=0).astype(float)
    if len(X) < d + 2 or np.linalg.matrix_rank(X[1:] - X[0]) < d: continue
    try: H = ConvexHull(X)
    except QhullError: continue
    if len(H.vertices) < d + 2: continue
    E = np.unique(np.round(H.equations, 7), axis=0)         # one row for each facet
    M = (np.abs(X @ E[:, :-1].T + E[:, -1]) < 1e-6)[H.vertices]
    n, f = M.shape; I = int(M.sum())
    last = I - (d - 1) * (n + f) + (d + 1) * (d - 2)        # Psi_(d-1)
    F = [sum(1 << i for i in range(n) if M[i, j]) for j in range(f)]; ridges = set()
    for A in F:                                             # ridges: maximal intersections of A with other facets
        C = {A & B for B in F if B != A}
        ridges |= {x for x in C if not any(x != y and x & y == x for y in C)}
    # 2 Psi_(d-2), with phi_(d-2) = d phi_(d-1) / 2
    before = 2 * sum(bin(x).count('1') - d + 2 for x in ridges) + 2 * (I - d * f) - d * ((d - 1) * n - (d + 1) * (d - 2))
    assert last >= 0 and before >= 0 and (last == 0) == (before == 0), X.astype(int).tolist()
    count += 1; zeros += last == 0
print('d = %d, coordinates 0..%d: %d polytopes, %d with Psi = 0, no violation' % (d, top, count, zeros))
