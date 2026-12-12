"""Exact arithmetic checks for mixed-parity and center-sensitive determinants.

These checks supplement the algebraic proofs in determinant_notes.txt. They do
not claim to prove Rudin's conjecture or establish any estimate by experiment.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, gcd
from random import Random


def determinant(matrix):
    a = [list(map(Fraction, row)) for row in matrix]
    sign = 1
    answer = Fraction(1)
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            sign *= -1
        value = a[i][i]
        answer *= value
        for j in range(i + 1, len(a)):
            coefficient = a[j][i] / value
            for k in range(i + 1, len(a)):
                a[j][k] -= coefficient * a[i][k]
    return sign * answer


def factorial_product(k):
    answer = 1
    for j in range(k):
        answer *= factorial(j)
    return answer


def vandermonde(values):
    answer = 1
    for i, j in combinations(range(len(values)), 2):
        answer *= values[j] - values[i]
    return answer


def check(roots):
    roots = sorted(roots)
    m = len(roots)
    u = roots[0]
    q = 0
    for x in roots[1:]:
        q = gcd(q, x * x - u * u)
    n = [(x * x - u * u) // q for x in roots]
    for even_rows in range(m + 1):
        odd_rows = m - even_rows
        matrix = [[comb(t, j) for t in n] for j in range(even_rows)]
        matrix += [[x * comb(t, j) for x, t in zip(roots, n)]
                   for j in range(odd_rows)]
        degrees = list(range(0, 2 * even_rows, 2))
        degrees += list(range(1, 2 * odd_rows, 2))
        alternant = determinant([[x ** degree for x in roots]
                                 for degree in degrees])
        exponent = comb(even_rows, 2) + comb(odd_rows, 2)
        divisor = q ** exponent * factorial_product(even_rows) * factorial_product(odd_rows)
        integral = determinant(matrix)
        assert integral.denominator == 1 and integral != 0
        assert alternant == divisor * integral
        assert alternant % vandermonde(roots) == 0
    if m % 2 == 0:
        r = m // 2
        divisor = q ** (r * (r - 1) + 1) * factorial_product(r + 1) * factorial_product(r - 1)
        assert (sum(roots) * vandermonde(roots)) % divisor == 0
    order = m - 1
    coefficient = Fraction(1)
    for j in range(order):
        coefficient *= Fraction(1, 2) - j
    coefficient = abs(coefficient) / factorial(order)
    lower = u ** (2 * m - 3) * factorial_product(m - 1)
    upper = coefficient * q ** (m - 1) * vandermonde(n)
    assert lower <= upper


if __name__ == '__main__':
    rng = Random(20261120)
    examples = 0
    # Includes both singular and nonsingular congruences, and several centers.
    for q, a in [(1, 0), (8, 1), (24, 1), (120, 49), (185640, 49921)]:
        pool = [x for x in range(1, 11000) if (x * x - a) % q == 0]
        for m in range(2, 9):
            if len(pool) < m:
                continue
            for repetition in range(8):
                check(rng.sample(pool, m))
                examples += 1
    print({'root_sets_checked': examples,
           'all_mixed_parity_identities': 'passed',
           'all_center_inequalities': 'passed'})
