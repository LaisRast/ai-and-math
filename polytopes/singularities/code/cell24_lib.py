"""
The regular 24-cell in the centered model, exactly (library for the cell24_* tools).

Model: x = (w_0, ..., w_23, b_0, ..., b_23) in Q^192, equations
w_i . b_j = 1 for the 144 incidences.  Regular realization x_0:
    vertices  w_i : the 24 permutations of (+-1, +-1, 0, 0),
    normals   b_j : +-e_k (8) and (+-1/2, +-1/2, +-1/2, +-1/2) (16).

Provides
    data()      dictionary with
        W, B, inc        vertices, normals, incidences (i, j)
        J                144 x 192 Jacobian at x_0
        K                basis matrix of ker J (52 rows)
        Gau              24 x 192 matrix of the infinitesimal projective maps (gauge)
        M                basis matrix of the moduli  M = ker J  cap  gauge^perp (28 rows)
        S                basis matrix of the stresses = left kernel of J (4 rows)
        A                the 4 symmetric 28 x 28 matrices of the forms Q_omega on M
                         (Q_omega(xi) = sum omega_ij <wdot_i, bdot_j>)
    local_data(W, B, inc)   the same at an arbitrary realization
    signature(A)            exact signature of a rational symmetric matrix
    full_representation(d)  matrices of all 1152 group elements on M and on S
    group()     the 1152 orthogonal 4 x 4 matrices of the symmetry group W(F_4)
    act(g, d)   (P, RM, RS): 192 x 192 matrix of g on configurations, its matrix on M
                (row convention: M * P^t = RM * M) and on the stresses (S' = RS * S)

All arithmetic is over Q.
"""
import itertools

from sage.all import QQ, matrix, vector, identity_matrix, zero_matrix

_cache = {}


def vertices():
    out = []
    for a, b in itertools.combinations(range(4), 2):
        for s in (1, -1):
            for t in (1, -1):
                v = [0, 0, 0, 0]
                v[a] = s
                v[b] = t
                out.append(vector(QQ, v))
    return out


def normals():
    out = []
    for a in range(4):
        for s in (1, -1):
            v = [0, 0, 0, 0]
            v[a] = s
            out.append(vector(QQ, v))
    for s in itertools.product((1, -1), repeat=4):
        out.append(vector(QQ, s) / 2)
    return out


def gauge_matrix(W, B):
    """Infinitesimal projective maps x -> (Ax + c)/(d.x + 1):
    wdot = A w + c - (d.w) w,   bdot = -A^t b + d - (c.b) b."""
    n = len(W)
    rows = []
    for a in range(4):
        for b in range(4):
            A = matrix(QQ, 4, 4)
            A[a, b] = 1
            rows.append([A * w for w in W] + [-A.transpose() * h for h in B])
    for a in range(4):
        c = vector(QQ, [1 if k == a else 0 for k in range(4)])
        rows.append([c for w in W] + [-(c * h) * h for h in B])
    for a in range(4):
        d = vector(QQ, [1 if k == a else 0 for k in range(4)])
        rows.append([-(d * w) * w for w in W] + [d for h in B])
    return matrix(QQ, [sum((list(v) for v in r), []) for r in rows])


def jacobian(W, B, inc):
    n = len(W)
    J = matrix(QQ, len(inc), 4 * (n + len(B)))
    for r, (i, j) in enumerate(inc):
        for k in range(4):
            J[r, 4 * i + k] = B[j][k]
            J[r, 4 * (n + j) + k] = W[i][k]
    return J


def form_matrices(Mb, S, inc, n):
    """Symmetric matrices of Q_omega (omega the rows of S) in the basis Mb (rows)."""
    m = Mb.nrows()
    out = []
    for om in S.rows():
        L = matrix(QQ, 4 * n, 4 * n)       # sum omega_ij  wdot_i (x) bdot_j
        for r, (i, j) in enumerate(inc):
            if om[r] != 0:
                for k in range(4):
                    L[4 * i + k, 4 * j + k] += om[r]
        Wd = Mb[:, :4 * n]
        Bd = Mb[:, 4 * n:]
        C = Wd * L * Bd.transpose()
        out.append((C + C.transpose()) / 2)
    return out


def local_data(W, B, inc):
    """J, ker J, gauge, moduli, stresses and forms at an arbitrary realization (W, B)."""
    n = len(W)
    J = jacobian(W, B, inc)
    K = J.right_kernel().basis_matrix()
    Gau = gauge_matrix(W, B)
    assert Gau.rank() == 24 and (J * Gau.transpose()).is_zero()
    # moduli: orthogonal complement of the gauge inside ker J
    M = (K * Gau.transpose()).left_kernel().basis_matrix() * K
    S = J.left_kernel().basis_matrix()
    A = form_matrices(M, S, inc, n)
    return dict(W=W, B=B, inc=inc, J=J, K=K, Gau=Gau, M=M, S=S, A=A)


def data():
    if "d" in _cache:
        return _cache["d"]
    W, B = vertices(), normals()
    inc = [(i, j) for i in range(24) for j in range(24) if W[i] * B[j] == 1]
    assert len(inc) == 144
    assert all(W[i] * B[j] < 1 for i in range(24) for j in range(24) if (i, j) not in set(inc))
    d = local_data(W, B, inc)
    _cache["d"] = d
    return d


def signature(Amat):
    """(positive, negative, zero) for a symmetric rational matrix, exactly."""
    from sage.all import QuadraticForm
    if Amat.is_zero():
        return (0, 0, Amat.nrows())
    return tuple(QuadraticForm(QQ, 2 * Amat).signature_vector())


def full_representation(d):
    """dict g -> (RM, RS) for all 1152 group elements (g an immutable 4 x 4 matrix)."""
    if "rep" in _cache:
        return _cache["rep"]
    roots = vertices() + normals()
    I4 = identity_matrix(QQ, 4)
    gens = []
    for r in roots:
        s = I4 - 2 * matrix(QQ, 4, 4, [r[a] * r[b] for a in range(4) for b in range(4)]) / (r * r)
        _, RM, RS = act(s, d)
        gens.append((s, RM, RS))
    e = identity_matrix(QQ, 4)
    e.set_immutable()
    rep = {e: (identity_matrix(QQ, d["M"].nrows()), identity_matrix(QQ, d["S"].nrows()))}
    frontier = [e]
    while frontier:
        new = []
        for g in frontier:
            for s, RM, RS in gens:
                h = s * g
                h.set_immutable()
                if h not in rep:
                    rep[h] = (rep[g][0] * RM, rep[g][1] * RS)
                    new.append(h)
        frontier = new
    assert len(rep) == 1152
    _cache["rep"] = rep
    return rep


def group():
    if "g" in _cache:
        return _cache["g"]
    roots = vertices() + normals()
    gens = []
    for r in roots:
        gens.append(identity_matrix(QQ, 4) - 2 * matrix(QQ, 4, 4, [r[a] * r[b] for a in range(4) for b in range(4)]) / (r * r))
    seen = {tuple(identity_matrix(QQ, 4).list()): identity_matrix(QQ, 4)}
    frontier = [identity_matrix(QQ, 4)]
    while frontier:
        new = []
        for g in frontier:
            for s in gens:
                h = s * g
                key = tuple(h.list())
                if key not in seen:
                    seen[key] = h
                    new.append(h)
        frontier = new
    G = list(seen.values())
    for g in G:
        g.set_immutable()
    assert len(G) == 1152
    _cache["g"] = G
    return G


def perm_matrix(g, d):
    """192 x 192 matrix P of x -> g.x :  (g.x)_{sigma(i)} = g x_i for vertices and normals."""
    W, B = d["W"], d["B"]
    iw = {tuple(w): i for i, w in enumerate(W)}
    ib = {tuple(b): j for j, b in enumerate(B)}
    P = matrix(QQ, 192, 192)
    sig, tau = [], []
    for i, w in enumerate(W):
        t = iw[tuple(g * w)]
        sig.append(t)
        P[4 * t:4 * t + 4, 4 * i:4 * i + 4] = g
    for j, b in enumerate(B):
        t = ib[tuple(g * b)]
        tau.append(t)
        P[96 + 4 * t:96 + 4 * t + 4, 96 + 4 * j:96 + 4 * j + 4] = g
    return P, sig, tau


def act(g, d):
    P, sig, tau = perm_matrix(g, d)
    M, S, inc = d["M"], d["S"], d["inc"]
    RM = M.solve_left(M * P.transpose())          # RM * M = M * P^t
    idx = {e: r for r, e in enumerate(inc)}
    E = matrix(QQ, 144, 144)
    for r, (i, j) in enumerate(inc):
        E[idx[(sig[i], tau[j])], r] = 1
    RS = S.solve_left(S * E.transpose())
    return P, RM, RS


if __name__ == "__main__":
    d = data()
    print("rank J =", d["J"].rank(), " dim ker J =", d["K"].nrows(), " gauge =", d["Gau"].rank(),
          " moduli =", d["M"].nrows(), " stresses =", d["S"].nrows())
    for k, A in enumerate(d["A"]):
        print("form of basis stress", k, ": signature (+, -, 0) =", signature(A))
    print("group order", len(group()))
