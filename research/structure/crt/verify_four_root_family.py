#!/usr/bin/env python3
"""Exact symbolic identities and finite sample certificates for four_root_family.md."""
from functools import reduce
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sympy as sp


def main():
    R = sp.symbols('r')
    u, v, w, z = 2*R+3, R+5, 5*R-1, 3*R-2
    A, B, C = 7*u*v, 13*v*w, 17*u*w
    G = 1547*u*v*w*z
    center = 60*R**3 + 129*R**2 - 252*R - 79
    checks = [
        B-A-17*v*z,
        C-A-26*u*z,
        C-B-7*w*z,
        221*A*(A+center)-G*(4*R+13),
        119*B*(B+center)-2*G*(5*R+12),
        91*C*(C+center)-G*(20*R+13),
        A*B*(B-A)-G*v**2,
        A*C*(C-A)-2*G*u**2,
        B*C*(C-B)-G*w**2,
        G-C**2-u*w*(1751*R**2+16354*R-14603),
        G*C-center*(center+C)-2*(R+5)*(3*R-2)*(1314350*R**4+3417190*R**3+1434977*R**2-1023233*R+118859),
    ]
    assert all(sp.expand(p) == 0 for p in checks)
    samples = []
    for t in [0, 1, 2, 10, 100, 1000]:
        r = 1378+3094*t
        uu, vv, ww, zz = 2*r+3, r+5, 5*r-1, 3*r-2
        ds = [0, 7*uu*vv, 13*vv*ww, 17*uu*ww]
        gg = 1547*uu*vv*ww*zz
        cc = 60*r**3 + 129*r*r - 252*r - 79
        roots = [cc+2*d for d in ds]
        indices = [0, 25+56*t, 116+260*t, 303+680*t]
        assert reduce(gcd, ds) == 1
        assert reduce(gcd, [a*b*(b-a) for a, b in combinations(ds[1:], 2)]) == gg
        assert all(x*x == cc*cc+4*gg*n for x, n in zip(roots, indices))
        assert ds[-1]**2 < gg
        samples.append({'t': t, 'r': r, 'offsets': ds, 'G': gg, 'q': 4*gg,
                        'center': cc, 'roots': roots, 'indices': indices,
                        'N': indices[-1]+1, 'all_exact_assertions_passed': True})
    result = {'symbolic_identity_count': len(checks), 'symbolic_identities_passed': True,
              'sample_count': len(samples), 'samples': samples,
              'scope': 'The symbolic identities and the accompanying proof establish all integer t>=0; the samples are only checks.'}
    out = Path(__file__).with_name('four_root_family_exact.json')
    out.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'samples'}, indent=2))


if __name__ == '__main__':
    main()
