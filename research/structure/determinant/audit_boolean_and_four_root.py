"""Independent audits of the Boolean arc certificate and four-root family.

The Boolean audit uses Fraction Gaussian elimination, independent of the
certificate generator's Leibniz formula. The family audit uses symbolic
coefficient expansion, exact integer specializations, and a separate expansion
of the positive-lattice optimality margin. Requires SymPy for the symbolic part.
The accompanying mathematical notes, not finitely many tests, prove positivity
and the identities for every parameter.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sympy as sym

HERE = Path(__file__).resolve().parent
CRT = HERE.parent / 'crt'


def matrix_rank(rows):
    a = [list(map(Fraction, row)) for row in rows]
    rank = 0
    for column in range(len(a[0])):
        pivot = next((i for i in range(rank, len(a)) if a[i][column]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        value = a[rank][column]
        for j in range(column, len(a[0])):
            a[rank][j] /= value
        for i in range(len(a)):
            if i != rank:
                value = a[i][column]
                for j in range(column, len(a[0])):
                    a[i][j] -= value * a[rank][j]
        rank += 1
        if rank == len(a):
            break
    return rank


def audit_boolean():
    source = CRT / 'boolean_arc_exact.json'
    data = json.loads(source.read_text())
    witnesses = data['dependent_four_witness_for_every_six']
    vectors = {k: tuple((k >> i) & 1 for i in range(4)) for k in range(1, 16)}
    assert len(witnesses) == 5005
    count = 0
    for six in combinations(range(1, 16), 6):
        key = ','.join(map(str, six))
        four = witnesses[key]
        assert len(four) == 4 and len(set(four)) == 4
        assert set(four).issubset(six)
        assert matrix_rank([vectors[x] for x in four]) < 4
        count += 1
    example = [1, 2, 4, 8, 15]
    assert all(matrix_rank([vectors[x] for x in four]) == 4
               for four in combinations(example, 4))
    return {'all_six_subsets_checked': count,
            'rank_method': 'Exact Fraction Gaussian elimination',
            'five_arc_verified': example,
            'source_sha256': sha256(source.read_bytes()).hexdigest()}


def audit_family():
    R = sym.symbols('R')
    u, v, w, z = 2*R+1183, R+595, 5*R+2949, 3*R+1768
    A, B, C = 7*u*v, 13*v*w, 17*u*w
    G = 1547*u*v*w*z
    center = 60*R**3+106329*R**2+62809968*R+12367496141
    identities = [
        B-A-17*v*z,
        C-A-26*u*z,
        C-B-7*w*z,
        221*A*(A+center)-(4*R+2373)*G,
        119*B*(B+center)-2*(5*R+2962)*G,
        91*C*(C+center)-(20*R+11813)*G,
        A*B*(B-A)-G*v*v,
        A*C*(C-A)-2*G*u*u,
        B*C*(C-B)-G*w*w,
        1547*v*z-289*u*w-(1751*R**2+2082534*R+619157357),
    ]
    assert all(sym.expand(expression) == 0 for expression in identities)
    r = sym.symbols('r')
    shifted_center = 60*r**3+129*r**2-252*r-79
    assert sym.expand(center.subs(R, r-590)-shifted_center) == 0
    margin = 2*(r+5)*(3*r-2)*(1314350*r**4+3417190*r**3
                             +1434977*r**2-1023233*r+118859)
    assert sym.expand((G*C-center*(center+C)).subs(R, r-590)-margin) == 0
    examples = []
    for t in [0, 1, 2, 5, 17, 100]:
        value = 788+3094*t
        a, b, c, g, start = [int(expression.subs(R, value))
                              for expression in [A, B, C, G, center]]
        assert gcd(gcd(a, b), c) == 1
        assert gcd(gcd(a*b*(b-a), a*c*(c-a)), b*c*(c-b)) == g
        assert c*c < g
        roots = [start, start+2*a, start+2*b, start+2*c]
        assert all((x*x-start*start) % (4*g) == 0 for x in roots)
        indices = [(x*x-start*start)//(4*g) for x in roots]
        assert indices == [0, 25+56*t, 116+260*t, 303+680*t]
        assert start > 0 and start*(start+c) < g*c
        assert c*(start+c)//g == 303+680*t
        examples.append({'t': t, 'Phi': 303+680*t,
                         'indices': indices, 'h1_optimality_margin_positive': True})
    return {'core_polynomial_identities_checked': len(identities),
            'shifted_center_identity_checked': True,
            'factored_optimality_margin_checked': True,
            'symbolic_method': 'Exact polynomial expansion in SymPy',
            'integer_specializations': examples}


if __name__ == '__main__':
    result = {'status': 'all checks passed',
              'boolean': audit_boolean(), 'four_root_family': audit_family()}
    (HERE / 'boolean_and_four_root_audit.json').write_text(
        json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))
