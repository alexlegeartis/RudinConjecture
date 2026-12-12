"""Small exact regression tests for the working notes, independent of SymPy."""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod


def benchmark(n):
    m = isqrt(24*n - 23)
    return (m + 1)//6 + (m + 5)//6


def index(k):
    return (3*k*k - 2*k)//8 if k % 2 == 0 else (3*k*k - 4*k + 1)//8


def vandermonde(ns):
    return prod(y - x for x, y in combinations(ns, 2))


def check_five(q, roots):
    a = roots[0]**2
    ns = [(x*x - a)//q for x in roots]
    assert len(roots) == 5 and all(x*x == a + q*n for x, n in zip(roots, ns))
    assert gcd(a, q) == 1
    V = vandermonde(ns)
    minors = [vandermonde(ns[:i] + ns[i+1:]) for i in range(5)]
    g = gcd(*minors)
    b = [(-1)**i * m//g for i, m in enumerate(minors)]
    moments = [sum(w*n**j for w, n in zip(b, ns)) for j in range(5)]
    assert moments == [0, 0, 0, 0, V//g]
    A = prod(x**(2*w) for x, w in zip(roots, b) if w > 0)
    B = prod(x**(-2*w) for x, w in zip(roots, b) if w < 0)
    d = gcd(A, B)
    u, v, c = A//d, (B-A)//d, B//d
    assert u + v == c and 0 < u < c and gcd(u, v) == 1
    assert v % q**4 == 0
    # The proof bounds the radical by this multiple. No factorization required.
    R_upper = prod(roots)*q*(v//q**4)
    assert (4*g)**5 * q**4 * R_upper**8 <= V**5 * c**8
    L = ns[-1]
    assert sum(max(w, 0) for w in b) <= 2*L**6
    # Apply the height inequality before raising to a potentially huge power.
    assert roots[-1] <= q*L
    assert c <= roots[-1]**(2*sum(max(w, 0) for w in b))


def main():
    if not __debug__:
        raise SystemExit("These checks require Python assertions.")
    assert benchmark(157) == 21
    for k in range(1, 200):
        t = index(k)
        assert benchmark(t+1) == k
        if t:
            assert benchmark(t) == k-1
    pairs = [(31, 29), (17, 13), (11, 1)]
    assert all(x*x - y*y == 24*5 and y*y % 24 == 1 for x, y in pairs)
    u = [(x+y)//2 for x, y in pairs]
    v = [(x-y)//2 for x, y in pairs]
    assert u == [30, 15, 6] and v == [1, 2, 5]
    assert [[int(x % p == 0) for x in u] for p in (2, 3)] == [[1, 0, 1], [1, 1, 1]]
    m = Fraction(u[1]*u[2]-v[1]*v[2], v[0]**2)
    n = Fraction(u[1]*v[2]-v[1]*u[2], u[0]**2)
    assert m == 80 and n == Fraction(7, 100) and m*n == Fraction(28, 5)
    assert (25*n).denominator != 1
    # Fractional linear interpolation in WORKING.md. Write w(t)=(s*t+b)/(t+f).
    r = [(y*y-1)//24 for _, y in pairs]
    w = [Fraction(x, y) for x, y in zip(u, v)]
    assert r == [35, 7, 0]
    f = (w[1]-w[0])/((w[0]-w[2])/r[0] - (w[1]-w[2])/r[1])
    s = w[0] + (w[0]-w[2])*f/r[0]
    g = w[2]*f/s
    assert all(s*(t+g)/(t+f) == z for t, z in zip(r, w))
    assert 5**2*(f-g)**4 == 16*prod((f+t)*(g+t) for t in r)
    # Check the factor pairs on a unit class with a larger 2-primary part.
    for q, roots in [(24, [1, 5, 7, 11, 13]), (48, [1, 7, 17, 23, 25])]:
        Q = q//4
        for x, y in combinations(roots, 2):
            assert (y*y-x*x) % q == 0
            d = prod(h for h in (Q//3, 3) if (x+y) % (2*h) == 0)
            a, b = (x+y)//(2*d), (y-x)//(2*(Q//d))
            assert d*a - (Q//d)*b == x and d*a + (Q//d)*b == y
            assert a*b*q == y*y-x*x
    cases = [(24, [1, 5, 7, 11, 13]), (8, [1, 3, 5, 7, 9]),
             (8, [3, 5, 7, 9, 11]), (3, [1, 2, 4, 5, 7])]
    for q, roots in cases:
        check_five(q, roots)
    print("Benchmark, mixed parity and five-hit examples passed.")


if __name__ == "__main__":
    main()
