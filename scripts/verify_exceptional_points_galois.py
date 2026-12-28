"""Deterministic verification stand for the exceptional-point paper.

C1  float64 eigenvalue splitting at conjugated Jordan blocks (EP_2, EP_3, EP_4) vs DP_2.
C2  exact discriminant, Yun square-free factorisation, primitive Sturm isolation and Weyr
    ladders for the hidden rational pencil with an EP_3 and a DP_2 at double roots.
C3  exact classification of the irrational coalescences of the second pencil over
    Q(sqrt 2) and Q(sqrt 5), with Galois-conjugate pairs computed independently.
C4  eigenvector conditioning of J_2(0) + eps E_21 vs an orthonormal Schur basis.
C5  coefficient growth of pseudo-remainder Sturm sequences with and without content
    removal, and exact bisection of a positivity gain against a float64 grid in a
    near-degenerate case.

Usage: python3 scripts/verify_exceptional_points_galois.py
Writes scripts/exceptional_points_galois_verification.json.
"""
import json
from fractions import Fraction as Fr
from math import gcd, log10
from pathlib import Path

import numpy as np
import scipy.linalg

SEED = 20261228
OUT = Path(__file__).resolve().parent / "exceptional_points_galois_verification.json"


# ---------------------------------------------------------------- exact fields
class QS:
    """a + b sqrt(d) with rational a, b."""

    def __init__(self, a, b=0, d=2):
        self.a, self.b, self.d = Fr(a), Fr(b), d

    def _c(self, o):
        return o if isinstance(o, QS) else QS(o, 0, self.d)

    def __add__(self, o):
        o = self._c(o); return QS(self.a + o.a, self.b + o.b, self.d)

    __radd__ = __add__

    def __neg__(self):
        return QS(-self.a, -self.b, self.d)

    def __sub__(self, o):
        return self + (-self._c(o))

    def __rsub__(self, o):
        return self._c(o) - self

    def __mul__(self, o):
        o = self._c(o)
        return QS(self.a * o.a + self.d * self.b * o.b, self.a * o.b + self.b * o.a, self.d)

    __rmul__ = __mul__

    def inv(self):
        n = self.a * self.a - self.d * self.b * self.b
        return QS(self.a / n, -self.b / n, self.d)

    def __truediv__(self, o):
        return self * self._c(o).inv()

    def __rtruediv__(self, o):
        return self._c(o) * self.inv()

    def __eq__(self, o):
        o = self._c(o); return self.a == o.a and self.b == o.b

    def conj(self):
        return QS(self.a, -self.b, self.d)

    def __float__(self):
        return float(self.a) + float(self.b) * self.d ** 0.5

    def __repr__(self):
        return f"{self.a}+{self.b}*sqrt({self.d})"


def is_zero(x):
    return x == 0


# ---------------------------------------------------------------- matrices
def mat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum((A[i][k] * B[k][j] for k in range(m)), Fr(0) * 0) for j in range(p)] for i in range(n)]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(c, A):
    return [[c * x for x in row] for row in A]


def eye(n, one=Fr(1)):
    return [[one if i == j else one * 0 for j in range(n)] for i in range(n)]


def rank(A):
    M = [row[:] for row in A]
    n, m = len(M), len(M[0])
    r = 0
    for c in range(m):
        piv = next((i for i in range(r, n) if not is_zero(M[i][c])), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(n):
            if i != r and not is_zero(M[i][c]):
                f = M[i][c] / M[r][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(m)]
        r += 1
    return r


def inverse(A):
    n = len(A)
    M = [list(A[i]) + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(i for i in range(c, n) if M[i][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        p = M[c][c]
        M[c] = [x / p for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[c][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def nullities(M, lam, kmax):
    n = len(M)
    N = mat_add(M, mat_scale(-lam, eye(n, M[0][0] * 0 + 1)))
    P = eye(n, M[0][0] * 0 + 1)
    out = []
    for _ in range(kmax):
        P = mat_mul(P, N)
        out.append(n - rank(P))
    return out


def charpoly(M):
    """Faddeev-LeVerrier: coefficients low -> high of det(x I - M)."""
    n = len(M)
    one = M[0][0] * 0 + 1
    c = [one * 0] * (n + 1)
    c[n] = one
    Mk = [[one * 0] * n for _ in range(n)]
    I = eye(n, one)
    for k in range(1, n + 1):
        Mk = mat_mul(M, mat_add(Mk, mat_scale(c[n - k + 1], I)))
        tr = sum((Mk[i][i] for i in range(n)), one * 0)
        c[n - k] = -tr / k
    return c


# ---------------------------------------------------------------- polynomials
def ptrim(p):
    p = list(p)
    while len(p) > 1 and is_zero(p[-1]):
        p.pop()
    return p


def pdeg(p):
    p = ptrim(p)
    return -1 if (len(p) == 1 and is_zero(p[0])) else len(p) - 1


def padd(p, q):
    n = max(len(p), len(q)); z = (p + q)[0] * 0
    return ptrim([(p[i] if i < len(p) else z) + (q[i] if i < len(q) else z) for i in range(n)])


def pscale(c, p):
    return ptrim([c * x for x in p])


def psub(p, q):
    return padd(p, pscale(-1, q))


def pmul(p, q):
    z = p[0] * 0
    r = [z] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] = r[i + j] + a * b
    return ptrim(r)


def pdivmod(a, b):
    a, b = ptrim(a), ptrim(b)
    z = a[0] * 0
    q = [z] * max(1, len(a) - len(b) + 1)
    r = list(a)
    while pdeg(r) >= pdeg(b) and pdeg(r) >= 0:
        k = pdeg(r) - pdeg(b)
        f = r[pdeg(r)] / b[pdeg(b)]
        q[k] = q[k] + f
        r = psub(r, [z] * k + [f * x for x in b])
    return ptrim(q), ptrim(r)


def pmonic(p):
    p = ptrim(p); return [x / p[-1] for x in p]


def pgcd(a, b):
    while pdeg(b) >= 0:
        a, b = b, pdivmod(a, b)[1]
    return pmonic(a)


def pderiv(p):
    return ptrim([p[i] * i for i in range(1, len(p))]) if len(p) > 1 else [p[0] * 0]


def peval(p, x):
    r = p[0] * 0
    for c in reversed(p):
        r = r * x + c
    return r


def interpolate(xs, ys):
    z = ys[0] * 0
    res = [z]
    for i, xi in enumerate(xs):
        term = [ys[i]]
        for j, xj in enumerate(xs):
            if j != i:
                term = pmul(term, [-xj / (xi - xj), Fr(1) / (xi - xj)])
        res = padd(res, term)
    return res


def yun(f):
    """Square-free decomposition: list of (factor, multiplicity)."""
    f = pmonic(f)
    out = []
    a = pgcd(f, pderiv(f))
    b = pdivmod(f, a)[0]
    c = pdivmod(pderiv(f), a)[0]
    d = psub(c, pderiv(b))
    i = 1
    while pdeg(b) > 0:
        fac = pgcd(b, d)
        b = pdivmod(b, fac)[0]
        c = pdivmod(d, fac)[0]
        d = psub(c, pderiv(b))
        if pdeg(fac) > 0:
            out.append((fac, i))
        i += 1
    return out


def sylvester_res(p, q):
    m, n = pdeg(p), pdeg(q)
    N = m + n
    S = [[Fr(0)] * N for _ in range(N)]
    for i in range(n):
        for j in range(m + 1):
            S[i][i + j] = p[m - j]
    for i in range(m):
        for j in range(n + 1):
            S[n + i][i + j] = q[n - j]
    return det(S)


def det(A):
    M = [row[:] for row in A]
    n = len(M); d = Fr(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]; d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            M[i] = [M[i][j] - f * M[c][j] for j in range(n)]
    return d


# ---------------------------------------------------------------- integer Sturm
def to_int_primitive(p):
    den = 1
    for c in p:
        den = den * Fr(c).denominator // gcd(den, Fr(c).denominator)
    q = [int(Fr(c) * den) for c in p]
    g = 0
    for c in q:
        g = gcd(g, abs(c))
    return [c // g for c in q] if g else q


def iprem(a, b):
    """Pseudo-remainder lc(b)^t a mod b; returns (remainder, t)."""
    a, b = list(a), list(b)
    db, lb = len(b) - 1, b[-1]
    t = 0
    while len(a) - 1 >= db and any(a):
        k = len(a) - 1 - db
        la = a[-1]
        a = [x * lb for x in a]
        t += 1
        for j in range(db + 1):
            a[k + j] -= la * b[j]
        a.pop()
        while len(a) > 1 and a[-1] == 0:
            a.pop()
    return a, t


def content(p):
    g = 0
    for c in p:
        g = gcd(g, abs(c))
    return g


def sturm_int(p, primitive):
    p = to_int_primitive(p)
    dp = [i * p[i] for i in range(1, len(p))]
    seq = [p, to_int_primitive(dp) if primitive else dp]
    while len(seq[-1]) > 1:
        a, b = seq[-2], seq[-1]
        r, t = iprem(a, b)
        s = 1 if (b[-1] > 0 or t % 2 == 0) else -1
        r = [-s * x for x in r]
        if not any(r):
            break
        if primitive:
            g = content(r)
            r = [c // g for c in r]
        seq.append(r)
    return seq


def max_bits(seq):
    return max(abs(c).bit_length() for p in seq for c in p)


def sign_var(vals):
    s = [v for v in vals if v != 0]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))


def sv_at(seq, x):
    return sign_var([peval([Fr(c) for c in p], x) for p in seq])


def isolate_roots(p, lo, hi, width):
    """Real roots of a square-free p in (lo, hi]: exact rational roots, or intervals."""
    seq = sturm_int(p, True)
    pf = [Fr(c) for c in to_int_primitive(p)]
    out = []
    stack = [(Fr(lo), Fr(hi))]
    while stack:
        a, b = stack.pop()
        n = sv_at(seq, a) - sv_at(seq, b)
        if n == 0:
            continue
        if n == 1 and b - a < width:
            out.append((a, b)); continue
        m = (a + b) / 2
        if peval(pf, m) == 0:
            out.append((m, m))
            w = width / 4
            stack += [(a, m - w), (m + w, b)]
            continue
        stack += [(a, m), (m, b)]
    return sorted(out)


# ---------------------------------------------------------------- C1
def c1():
    S = np.array([[2, 1, 0, 1], [1, 3, 1, 0], [0, 1, 2, 1], [1, 0, 1, 3]], dtype=float)
    Si = np.linalg.inv(S)
    lam = 0.5
    res = {}
    for q in (2, 3, 4):
        J = lam * np.eye(4)
        for i in range(q - 1):
            J[i, i + 1] = 1.0
        M = S @ J @ Si
        ev = np.linalg.eigvals(M)
        d = np.sort(np.abs(ev - lam))[::-1][:q]
        res[f"EP_{q}"] = {"radius": float(d.max()), "digits_lost": float(16 + log10(d.max()))}
    D = lam * np.eye(4); D[2, 2] = 2.0; D[3, 3] = -1.0
    ev = np.linalg.eigvals(S @ D @ Si)
    res["DP_2"] = {"radius": float(np.sort(np.abs(ev - lam))[:2].max())}
    eps = np.finfo(float).eps
    res["eps_mach"] = float(eps)
    res["kappa_S"] = float(np.linalg.cond(S))
    ok = (res["DP_2"]["radius"] < 1e-13 and res["EP_2"]["radius"] > 1e-10
          and res["EP_2"]["radius"] < res["EP_3"]["radius"] < res["EP_4"]["radius"]
          and res["EP_4"]["radius"] > 1e-5)
    return {"measured": res, "pass": bool(ok)}


# ---------------------------------------------------------------- exact pencils
S4 = [[Fr(x) for x in r] for r in
      mat_mul([[1, 0, 0, 0], [2, 1, 0, 0], [-1, 3, 1, 0], [1, -2, 1, 1]],
              [[1, 1, 0, 2], [0, 1, -1, 0], [0, 0, 1, 1], [0, 0, 0, 1]])]
S4i = inverse(S4)


def hidden(A0, A1):
    return mat_mul(mat_mul(S4, A0), S4i), mat_mul(mat_mul(S4, A1), S4i)


def pencil_at(H0, H1, mu):
    one = mu * 0 + 1
    return [[H0[i][j] * one + mu * H1[i][j] for j in range(4)] for i in range(4)]


def bivariate_charpoly(H0, H1):
    xs = [Fr(k) for k in range(7)]
    cps = [charpoly(pencil_at(H0, H1, x)) for x in xs]
    coeffs = [interpolate(xs, [cp[i] for cp in cps]) for i in range(5)]
    for x in (Fr(17), Fr(-23, 7)):
        cp = charpoly(pencil_at(H0, H1, x))
        assert all(peval(coeffs[i], x) == cp[i] for i in range(5))
    return coeffs


def disc_poly(coeffs):
    xs = [Fr(k) for k in range(-12, 19)]
    vals = []
    for x in xs:
        p = [peval(c, x) for c in coeffs]
        vals.append(sylvester_res(p, pderiv(p)))
    D = interpolate(xs, vals)
    for x in (Fr(31), Fr(-5, 3)):
        p = [peval(c, x) for c in coeffs]
        assert peval(D, x) == sylvester_res(p, pderiv(p))
    return D


def poly_at_mu(coeffs, mu):
    return [peval(c, mu) for c in coeffs]


def multiple_root(p):
    g = pgcd(p, pderiv(p))
    if pdeg(g) == 1:
        return -g[0] / g[1], 1
    # g = (x - r)^k
    r = -g[-2] / (g[-1] * pdeg(g))
    return r, pdeg(g)


def classify(nus):
    alg = nus[-1]
    if nus[0] == 1 and alg >= 2:
        return f"EP_{alg}"
    if nus[0] == alg and alg >= 2:
        return f"DP_{alg}"
    return "other"


def comp3(mu):
    return [[0, 0, 2 * mu, 0], [1, 0, 3 * mu, 0], [0, 1, 0, 0], [0, 0, 0, mu - 4]]


def c2():
    A0 = [[Fr(x) for x in r] for r in comp3(0)]
    A1 = [[Fr(x) for x in r] for r in [[0, 0, 2, 0], [0, 0, 3, 0], [0, 0, 0, 0], [0, 0, 0, 1]]]
    H0, H1 = hidden(A0, A1)
    dense = sum(1 for r in H0 for x in r if x != 0)
    coeffs = bivariate_charpoly(H0, H1)
    D = disc_poly(coeffs)
    closed = [Fr(108)]
    for f in ([0, 1], [0, 1], [-1, 1], [-2, 1], [-2, 1], [32, -13, 1], [32, -13, 1]):
        closed = pmul(closed, [Fr(c) for c in f])
    disc_matches = (D == closed)
    sqf = yun(D)
    sqf_desc = {str(m): [str(c) for c in f] for f, m in sqf}
    squarefree = [Fr(1)]
    for f, _ in sqf:
        squarefree = pmul(squarefree, f)
    roots = isolate_roots(squarefree, -20, 20, Fr(1, 10 ** 100))
    widths = [float(b - a) for a, b in roots]
    approx = [float((a + b) / 2) for a, b in roots]
    pts = {}
    for mu in (Fr(0), Fr(1), Fr(2)):
        p = poly_at_mu(coeffs, mu)
        lam, _ = multiple_root(p)
        M = pencil_at(H0, H1, mu)
        nus = nullities(M, lam, 4)
        dmu = Fr(0)
        # d/dmu P(lam, mu) via exact difference of the interpolated polynomial
        for i, c in enumerate(coeffs):
            dmu += peval(pderiv(c), mu) * lam ** i
        pts[str(mu)] = {"lambda": str(lam), "nu": nus, "type": classify(nus),
                        "dmuP": str(dmu),
                        "disc_multiplicity": next(m for f, m in sqf if peval(f, mu) == 0)}
    for sgn in (1, -1):
        mu = QS(Fr(13, 2), Fr(sgn, 2), 41)
        p = [peval([QS(x, 0, 41) for x in c], mu) for c in coeffs]
        lam, _ = multiple_root(p)
        M = pencil_at([[QS(x, 0, 41) for x in r] for r in H0], [[QS(x, 0, 41) for x in r] for r in H1], mu)
        nus = nullities(M, lam, 4)
        pts[f"(13{'+' if sgn > 0 else '-'}sqrt41)/2"] = {"lambda": repr(lam), "nu": nus, "type": classify(nus)}
    ok = (disc_matches and pts["0"]["type"] == "EP_3" and pts["2"]["type"] == "DP_2"
          and pts["0"]["disc_multiplicity"] == 2 and pts["2"]["disc_multiplicity"] == 2
          and pts["0"]["dmuP"] == "-8" and pts["2"]["dmuP"] == "0" and pts["1"]["type"] == "EP_2"
          and all(pts[k]["type"] == "DP_2" for k in pts if "sqrt41" in k)
          and len(roots) == 5 and max(widths) < 1e-100)
    return {"measured": {"nonzero_entries_hidden_A0": dense, "disc_equals_closed_form": disc_matches,
                         "yun": sqf_desc, "isolated_roots": approx, "max_width": max(widths),
                         "points": pts}, "pass": bool(ok)}


def c3():
    Cb0 = [[0, 1], [-1, 0]]; Cb1 = [[1, 0], [-2, -1]]
    Db0 = [[0, 1], [1, 1]]; Db1 = [[1, 0], [0, 1]]
    def blk(X, Y):
        return [[Fr(X[i][j]) if i < 2 and j < 2 else (Fr(Y[i - 2][j - 2]) if i >= 2 and j >= 2 else Fr(0))
                 for j in range(4)] for i in range(4)]
    H0, H1 = hidden(blk(Cb0, Db0), blk(Cb1, Db1))
    coeffs = bivariate_charpoly(H0, H1)
    D = disc_poly(coeffs)
    sqf = yun(D)
    # rational roots of the square-free part
    sq = [Fr(1)]
    for f, _ in sqf:
        sq = pmul(sq, f)
    zi = to_int_primitive(sq)
    a0, an = abs(zi[0]), abs(zi[-1])
    cands = {Fr(s * p, q) for p in range(1, a0 + 1) if a0 % p == 0 for q in range(1, an + 1) if an % q == 0
             for s in (1, -1)} | {Fr(0)}
    rational_roots = [str(c) for c in cands if peval(sq, c) == 0]
    closed = pmul([Fr(-1), Fr(-2), Fr(1)], pmul([Fr(5), Fr(10), Fr(4)], [Fr(5), Fr(10), Fr(4)]))
    q, r = pdivmod(D, closed)
    proportional = pdeg(q) == 0 and pdeg(r) < 0
    pts = {}
    for name, mu, d in (("1+sqrt2", QS(1, 1, 2), 2), ("1-sqrt2", QS(1, -1, 2), 2),
                        ("(-5+sqrt5)/4", QS(Fr(-5, 4), Fr(1, 4), 5), 5),
                        ("(-5-sqrt5)/4", QS(Fr(-5, 4), Fr(-1, 4), 5), 5)):
        p = [peval([QS(x, 0, d) for x in c], mu) for c in coeffs]
        lam, _ = multiple_root(p)
        M = pencil_at([[QS(x, 0, d) for x in row] for row in H0], [[QS(x, 0, d) for x in row] for row in H1], mu)
        nus = nullities(M, lam, 4)
        pts[name] = {"lambda": repr(lam), "nu": nus, "type": classify(nus)}
    conj_ok = (pts["1+sqrt2"]["nu"] == pts["1-sqrt2"]["nu"]
               and pts["(-5+sqrt5)/4"]["nu"] == pts["(-5-sqrt5)/4"]["nu"])
    ok = (not rational_roots and proportional and conj_ok
          and pts["1+sqrt2"]["type"] == "EP_2" and pts["(-5+sqrt5)/4"]["type"] == "DP_2")
    return {"measured": {"rational_roots_of_discriminant": rational_roots,
                         "disc_proportional_to_closed_form": proportional,
                         "disc_constant": str(q[0]) if proportional else None,
                         "collision_points": len(pts), "points": pts, "galois_conjugates_agree": conj_ok},
            "pass": bool(ok)}


def c4():
    rows = []
    for e in np.logspace(-14, -2, 13):
        s = np.sqrt(e)
        V = np.array([[1, 1], [s, -s]]) / np.sqrt(1 + e)
        J = np.array([[0.0, 1.0], [e, 0.0]])
        T, Q = scipy.linalg.schur(J)
        kf = np.linalg.norm(V, "fro") * np.linalg.norm(np.linalg.inv(V), "fro")
        rows.append({"eps": float(e), "kappa2_V": float(np.linalg.cond(V)), "kappaF_V": float(kf),
                     "kappaF_formula": float((1 + e) / s), "kappa2_Q": float(np.linalg.cond(Q)),
                     "orth_defect": float(np.abs(Q.T @ Q - np.eye(2)).max())})
    ok = all(abs(r["kappaF_V"] / r["kappaF_formula"] - 1) < 1e-6 and abs(r["kappa2_Q"] - 1) < 1e-14
             for r in rows)
    return {"measured": {"rows": rows}, "pass": bool(ok)}


def c5():
    W = [Fr(1)]
    for k in range(1, 21):
        W = pmul(W, [Fr(-k), Fr(1)])
    naive = sturm_int(W, False)
    prim = sturm_int(W, True)
    naive_bits, prim_bits = max_bits(naive), max_bits(prim)
    roots_W = sv_at(prim, Fr(0)) - sv_at(prim, Fr(21))
    # near-degenerate positivity test: B(u) = prod_j ((u - u_j)^2 + delta^2), A = -1
    delta = Fr(1, 10 ** 10)
    us = [Fr(-7, 9) + Fr(1, 3 * 10 ** 7), Fr(-1, 7), Fr(3, 11), Fr(5, 6) + Fr(1, 7 * 10 ** 6)]
    B = [Fr(1)]
    for uj in us:
        B = pmul(B, [uj * uj + delta * delta, -2 * uj, Fr(1)])
    def shield(k):
        p = psub(B, [Fr(k)])
        seq = sturm_int(p, True)
        return (sv_at(seq, Fr(-1)) - sv_at(seq, Fr(1)) == 0 and peval(p, Fr(-1)) > 0
                and peval(p, Fr(1)) > 0)
    lo, hi = Fr(0), Fr(1)
    while not shield(lo) or shield(hi):
        hi *= 2
    for _ in range(200):
        mid = (lo + hi) / 2
        if shield(mid):
            lo = mid
        else:
            hi = mid
    kstar = float(lo)
    grid = np.linspace(-1.0, 1.0, 50000)
    Bf = np.ones_like(grid)
    for uj in us:
        Bf *= (grid - float(uj)) ** 2 + float(delta) ** 2
    kgrid = float(Bf.min())
    ratio = kgrid / kstar
    ok = (prim_bits < naive_bits and roots_W == 20 and ratio > 2000 and shield(lo) and not shield(hi))
    return {"measured": {"naive_max_bits": naive_bits, "primitive_max_bits": prim_bits,
                         "sturm_count_W20": roots_W, "kstar_exact_bracket": [float(lo), float(hi)],
                         "kstar_grid": kgrid, "overestimate_ratio": ratio,
                         "bisection_rel_width": float((hi - lo) / hi)}, "pass": bool(ok)}


def main():
    res = {"seed": SEED}
    for name, fn in (("C1", c1), ("C2", c2), ("C3", c3), ("C4", c4), ("C5", c5)):
        res[name] = fn()
        print(name, res[name]["pass"], flush=True)
    res["all_ok"] = all(res[k]["pass"] for k in ("C1", "C2", "C3", "C4", "C5"))
    OUT.write_text(json.dumps(res, indent=1, sort_keys=True))
    print("all_ok", res["all_ok"])


if __name__ == "__main__":
    main()
