"""Replay the certificate and the binary count in notes/rank-selection.tex."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("The certificate requires Python assertions")


def add_vector(pivots, new):
    """Gaussian elimination using symmetric differences of supports."""
    while new:
        j = min(new)
        if j not in pivots:
            pivots[j] = new
            return True
        new = new ^ pivots[j]
    return False


def square_class(x, p):
    assert x
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    if p == 2:
        return v % 2, (x - 1) // 2 % 2, (x * x - 1) // 8 % 2
    squares = {i**2 % p for i in range(1, p)}
    return v % 2, int(x % p not in squares), 0


def exponent(x, y, p):
    a, b, c = square_class(x, p)
    u, v, w = square_class(y, p)
    if p == 2:
        return (a*w + c*u + b*v) % 2
    return (a*v + b*u + ((p-1)//2)*a*u) % 2


def check_example():
    n = (0, 7, 13, 22, 28, 35)
    assert sum(n) % 2
    points = {
        2: (0, -7, -13, -22, -28, -1),
        3: (0, -7, -13, -22),
        5: (0, -7, -13, 1),
        7: (0, -7, -28, -14),
        11: (0, -7, -13, -28),
    }
    primes = (2, 3, 5, 7, 11, 13)
    for x, y in combinations(n, 2):
        d = y - x
        for p in primes:
            while d % p == 0:
                d //= p
        assert d == 1

    columns = [(-1, set(range(k))) for k in (2, 4)]
    for p, count in zip(primes, (4, 3, 2, 3, 2, 2)):
        pivots = {}
        add_vector(pivots, set(range(6)))
        for i, j in combinations(range(6), 2):
            if (n[j] - n[i]) % p == 0 and add_vector(pivots, {i, j}):
                columns.append((p, {i, j}))
        assert len(pivots) == count + 1
    assert len(columns) == 18

    equations = {}
    for p, rank in zip(points, (6, 9, 11, 12, 13)):
        for t in points[p]:
            b = [t + x for x in n]
            if 0 in b:
                b[b.index(0)] = prod(x for x in b if x)
            assert square_class(prod(b), p) == (0, 0, 0)
            row = {i for i, (q, mask) in enumerate(columns)
                   if sum(exponent(q, b[j], p) for j in mask) % 2}
            add_vector(equations, row)
        assert len(equations) == rank
    assert len(columns) - len(equations) - 4 == 1


def check_count():
    b = [0]*6
    for k in range(6, 57):
        b.append(min(b[j] + b[k-j] + sum(comb(j, i) * comb(k-j, 6-i)
                                         for i in (1, 3, 5))
                     for j in range(1, k)))
        assert b[k] * comb(k-1, 6) >= b[k-1] * comb(k, 6)
    assert [(b[k], comb(k, 6)) for k in (13, 22, 53, 56)] == [
        (860, 1716), (37841, 74613), (11747542, 22957480), (16619024, 32468436)]
    # Seven exact evaluations of an identity of degree at most six.
    for i in range(7):
        x = Fraction(i, 6)
        d = 2*x-1
        assert ((1 - d**6)/2 + Fraction(16, 31)*(x**6 + (1-x)**6 - 1)
                == Fraction(15, 62)*d**2*(1-d**2)*(1+2*d**2))


def check_ternary():
    # Test the integral formulas against the residues used in the C++ code.
    for b, c in ((b, c) for b in range(3) for c in range(3) if b != c):
        for r, s in product(range(3), repeat=2):
            first = Fraction(4) + Fraction(r-s, b-c)
            second = Fraction(-2) - Fraction(r, b-c)
            assert (first.numerator % 3 == 0) == ((4 + (r-s)*(b-c)) % 3 == 0)
            assert (second.numerator % 3 == 0) == ((-2 - r*(b-c)) % 3 == 0)
            for i, j in product(range(3), repeat=2):
                first_shift = Fraction(4) + Fraction(r-s-3*i+3*j, b-c+3*i-3*j)
                second_shift = Fraction(-2) - Fraction(r-3*i, b-c+3*i-3*j)
                assert (first_shift-first).numerator % 3 == 0
                assert (second_shift-second).numerator % 3 == 0


if __name__ == "__main__":
    check_example()
    check_count()
    check_ternary()
    print("Selection certificate, binary count and ternary residues passed.")
