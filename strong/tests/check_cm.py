#!/usr/bin/env python3
"""Rational bounds for the scalar comparisons in cm-vf.tex."""

from fractions import Fraction as F
from math import prod
from check_window import upper, lower, PRIMES as primes

if not __debug__:
    raise SystemExit("Use Python with assertions enabled.")


def exp_lower(x):
    t = s = F(1)
    for i in range(1, 44):
        t *= x / F(i)
        s += t
    return s


def arctan(n, count):
    return sum(F((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(count))


def scalars():
    # Machin's identity, the alternating series for arctan and the
    # standard harmonic number inequalities for Euler's constant.
    assert 16*arctan(5, 6)-4*arctan(239, 5) > F(314159, 100000)
    assert 16*arctan(5, 7)-4*arctan(239, 6) < F(31416, 10000)
    pi0, pi1 = F(314159, 100000), F(31416, 10000)
    h = sum(F(1, j) for j in range(1, 5001))
    g0, g1 = h - upper(5000) - F(1, 5000), h - lower(5000)
    assert lower(314159, 100000)+g0 > F('1.72')
    assert upper(62832, 10000)+g1 < F('2.42')
    assert upper(2)-g0 < F('0.12')

    # The archimedean part and the mean of the limit formula.
    assert pi1 < F(22, 7) and lower(2) > F(2, 3)
    assert 3*pi0**2 > upper(230)**2 and 4*230 < F('.018')*229**2
    assert lower(314159, 300000) > F('.018')
    assert upper(4, 3)/2 < F('.144')
    assert 10*(230+2079) < 230*108 and 160 < 230
    assert (8*upper(2)-lower(10))/6 < F('.55')
    assert F('.55') + F('.144') + F('.018') == F('.712')

    # Bounds on the averages of missing conductor exponents.
    assert 2*upper(2) < F('1.4')
    assert upper(2)+upper(6)/4 < F('1.15')
    assert 2*upper(2)+3*upper(3)/4 < F('2.22')
    assert F(5, 4)**4 * (upper(5)/25 + (upper(5)+1)/10) < 1
    assert F('1.08')**2 > F('1.15') and F('1.23')**2 > F('1.5')
    assert 2*F('1.08') > F('1.5')

    # G(0), G(20) and comparisons in the two criteria.
    assert F('2.236')**2 < 5
    assert 9 + 4*F('2.236') - 2*upper(4236, 1000) > 15
    assert 29 - 2*upper(7) > 25
    assert 2*upper(4) < 3
    assert F('13.75')+F('1.15') < 15
    assert (23-F('17.05'))**2 > F('1.23')**2*20
    assert F(3)**2*20 > F('1.23')**2*25
    assert 4 + F('1.23')**2 < 9
    assert 13 + F('.712') < F('13.75')
    assert (F(11, 21)**2 * 6 * F('1.5')) < F('1.58')**2

    # Group the alternating weights by prime. Each total is nonnegative.
    M = 0
    for p in primes:
        if p > 256:
            break
        a, t, sign = p, F(0), 1
        while a <= 256:
            t += sign * (F(1, a) - F(1, 256))
            a *= p
            sign *= -1
        assert t > 0
        M += t * upper(p)
    assert M < F('3.071')
    assert 256*F('3.071') - 16*F('1.72') + F('2.42') < F('3.4')*225
    assert (2*upper(61)+2)**2 < 4*60*(1-F(1, 60))**4
    assert lower(61) > 1

    # Class numbers and the contribution from complex conjugation.
    assert F(64, 5)**4 < prod(primes[:6])
    start = F('8.5')
    assert start + F('3.4') + 2*start/15 + F('.12') < 17 - upper(17)
    assert 2-F(1)/start > 1+F(2, 15)
    for n, bound in [(9, F('9.6')), (10, F('11.25'))]:
        assert sum(lower(p) for p in primes[:n])/2 > bound
    for x, c, e, top in [(start, 512, 1, '7.6'), (F('9.6'), 1024, 1, '7.6'),
                         (F('11.25'), 10, 2, '7.6'), (F(15), 10, 2, '1.5')]:
        assert x > 2*e and c*x*x < F(top)*exp_lower(x/e)
    for r, a in [(start, start), (F('7.6'), 15), (F('1.5'), 60)]:
        assert r+F('3.4')+F(2, 15)*a+F('.67') < F('13.75')
    assert upper(4)/2 < F('.7')
    assert F('.7')+F('3.4')+F(2, 15)*F('.7')+F('.67')+F('2.8') < F('13.75')
    assert F('1.5') + F('.67') < F('2.2')
    print("Verified the CM scalar inequalities and the smoothed prime sum.")


if __name__ == "__main__":
    scalars()
