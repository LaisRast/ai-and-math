# The polytopes P (21 vertices, 24 facets) and X0 (29 vertices, 29 facets) of the text, exact.
# In Sage:  load("polytopes-P-and-X0.sage")
#   P, X0      Polyhedron objects over QQ(xi), 4 xi^3 = 7 xi + 4
#   VEC        name -> vector in K^5 (as in the text, up to positive factors), e.g. VEC['a0'], VEC['v4']
#   FORM       name -> linear form, for the facets T0, ..., S5 of P and the cuts h0, ..., h4
#   FACETS_P, FACETS_X0    facet -> names of its vertices
_x = polygen(QQ, 'x')
K = NumberField(4*_x^3 - 7*_x - 4, 'xi', embedding=RR(1.5479))
xi = K.gen()
# basis of R^5: c0, c1, c2, c3, c4;  c5 = c0 - c1 + c2 - c3 + c4
_e = identity_matrix(K, 5).rows()
def c(i):
    i = i % 6
    return _e[i] if i < 5 else _e[0] - _e[1] + _e[2] - _e[3] + _e[4]
def _a(i): return (xi + 3 + 2/xi)*c(i) - xi*c(i+3) + c(i+5)
def _b(i): return (1 + xi)*c(i) - xi*c(i+3) + 2*(1 + xi)*c(i+5)
def _d(i): return c(i) - (1 + xi)*c(i+1) + (2*xi^2 + 4*xi + 3)*c(i+2) - xi*c(i+4) + 2*(1 + xi)^2*c(i+5)
VEC = {}
for i in range(6):
    VEC['a%d' % i] = _a(i); VEC['b%d' % i] = _b(i); VEC['c%d' % i] = vector(K, c(i))
for i in range(3):
    assert _d(i) == _d(i+3)
    VEC['d%d' % i] = _d(i)
OLD = list(VEC)
# affine chart: divide by the sum of the values of the forms T_i (positive at every vertex)
_center = sum(VEC['c%d' % i] for i in range(6))
def _form(points, positive):
    k = matrix(K, points).right_kernel().basis()
    assert len(k) == 1
    return k[0] if k[0]*positive > 0 else -k[0]
_T = [_form([VEC['a%d' % i], VEC['b%d' % ((i+1) % 6)], VEC['c%d' % i], VEC['c%d' % ((i+2) % 6)]], _center) for i in range(6)]
_h = sum(_T)
assert all(_h*v > 0 for v in VEC.values())
_M = matrix(K, [f for f in _e if f != _e[0]] + [_h])       # the first 4 rows are coordinates, the last is the height
assert _M.is_invertible()
def affine(v):
    w = _M*v
    return tuple(w[:4]/w[4])
# Computing a convex hull over K takes Sage very long. So we compute the facets as in the text and give Sage both descriptions.
def _sh(name, i):
    n = 3 if name[0] == 'd' else 6
    return name[0] + str((int(name[1]) + i) % n)
FORM = {}
for _n, _f in (('T', 'a0 b1 c0 c2 d0'), ('Q', 'a0 b0 c0 c3 c5 d0'), ('R', 'a0 a1 a2 b0 b1 c2 d0'), ('S', 'a1 a2 b0 b2 c1 c2 c5 d0')):
    for i in range(6): FORM[_n + str(i)] = _form([VEC[_sh(p, i)] for p in _f.split()], _center)
def _facets(names):
    "the table of incidences; checks that all values are nonnegative and that every form is a facet"
    F = {}
    for f, h in FORM.items():
        val = {n: h*VEC[n] for n in names}
        assert all(t >= 0 for t in val.values())
        F[f] = [n for n in names if val[n] == 0]
        assert matrix(K, [VEC[n] for n in F[f]]).rank() == 4
    return F
from sage.geometry.polyhedron.parent import Polyhedra
def _poly(names):
    N = _M.inverse()
    return Polyhedra(K, 4, backend='field')([[list(affine(VEC[n])) for n in names], [], []],
        [[[w[4]] + list(w[:4]) for w in (h*N for h in FORM.values())], []], Vrep_minimal=True, Hrep_minimal=True)
FACETS_P = _facets(OLD); P = _poly(OLD)
# the five cuts
def _on_line(p, q, f):
    "the point of the edge pq at which the form f is zero"
    s, t = f*p, f*q
    assert s*t < 0
    return abs(t)*p + abs(s)*q
_pl = matrix(K, [VEC['a1'], VEC['b1'], VEC['a0'], VEC['a2'], VEC['c2']]).left_kernel().basis()[0]
assert _pl[0]*_pl[1] > 0       # v0 lies between a1 and b1
VEC['v0'] = _pl[0]*VEC['a1'] + _pl[1]*VEC['b1']
if _h*VEC['v0'] < 0: VEC['v0'] = -VEC['v0']
def _cut(name, pts): FORM[name] = _form([VEC[p] for p in pts.split()], VEC['c1'])
def _new(name, p, q, f): VEC[name] = _on_line(VEC[p], VEC[q], FORM[f])
_cut('h0', 'a3 b3 d1 v0')
for n, p, q in (('v1','a1','a2'), ('v2','a2','b2'), ('w','a2','c2'), ('v3','b1','c0')): _new(n, p, q, 'h0')
_cut('h1', 'a0 a2 c2 v3')
_cut('h2', 'c4 d2 v2 w')
for n, p, q in (('v4','a3','b3'), ('v5','b3','c2'), ('v6','b3','d0')): _new(n, p, q, 'h2')
_cut('h3', 'a4 c4 v4 v6')
_cut('h4', 'v1 v3 v4 v5')
for n, p, q in (('v7','w','c2'), ('v8','w','d2'), ('v9','w','v0'), ('v10','w','v2')): _new(n, p, q, 'h4')
NEW = [n for n in OLD if n not in ('a2', 'b1', 'b3')] + ['v%d' % i for i in range(11)]
FACETS_X0 = _facets(NEW); X0 = _poly(NEW)
