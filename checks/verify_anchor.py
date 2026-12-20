#!/usr/bin/env python3
"""Cross-check the short-multiplier test with signed exact slopes.
This is a differential test, not a proof of the C++ implementation.
Run from the root after building the StrongRudin library with Lake.
"""
import math
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

base = Path(__file__).resolve().parent.parent
# Each entry gives the signed numerator before dilation, denominator, dilation.
cases = [(24,1,1),(-24,49,1),(72,25,3),(-120,289,5),(8,1,1),(-8,9,1),
         (16,25,2),(64,5**2,1),(96,49,1),(-120,169,1),(119,121,1),
         (120,1,1),(0,1,1),(48,7**2,4),(48,1,3),(2**89,3**68,1),(2**130*17,11**42,17)]

def reference(q, b, records=False):
    # Test all blocks of consecutive hits containing the anchor.
    # Both signed offsets and all possible lengths are included.
    assert b == math.isqrt(b)**2
    hits = [t for t in range(-23002,23003) if (x := b+q*t) >= 0 and math.isqrt(x)**2 == x]
    zero = hits.index(0)
    for k in range(5 if records else 13, 249):
        bound = 3*k*k-2*k
        if k < 13 and k % 2:
            bound = 3*k*k-4*k+1
        for j in range(max(0,zero+1-k),min(zero+1,len(hits)+1-k)):
            if 8*(hits[j+k-1]-hits[j]) <= bound:
                return True
    return False

def run():
    slopes = [abs(Fraction(n,d*h)) for n,d,h in cases]
    rows = [(x.numerator, x.denominator) for x in slopes]
    scan = [reference(q,b) for q,b in rows]
    want = [int(ok and q>0 and q%8==0 and q!=24) for ok,(q,b) in zip(scan,rows)]
    assert any(scan) and not all(scan)
    with tempfile.TemporaryDirectory() as t:
        tmp = Path(t)
        cpp = tmp/'slope.cpp'
        cpp.write_text(r'''#include "quartet.hpp"
int main() {
    mpz_class n,d; int h;
    while(cin >> n >> d >> h) {
        mpq_class x(n,d); x.canonicalize();
        cout << !shortImpossible(x,h) << "\n";
    }
}
''')
        binary = tmp/'slope'
        subprocess.run(['g++','-O2','-std=c++17','-DSPECTRAL_WINDOW','-fopenmp',
                        '-I',str(base/'research/verification'),str(cpp),'-lgmpxx','-lgmp','-o',str(binary)],check=True)
        argv = ''.join(f'{n} {d} {h}\n' for n,d,h in cases)
        out = subprocess.check_output([str(binary)],input=argv,text=True)
        assert list(map(int,out.split()))==want
        # There are five hits in 1+120n at 0,1,3,7,8. The exact span
        # for five hits is seven, so the record test must reject them.
        assert not reference(120,1,records=True)
        small = [int(q>0 and q%8==0 and q!=24 and reference(q,b,records=True)) for q,b in rows]
        subprocess.run(['g++','-O2','-std=c++17','-DEARLY_WINDOW','-DRECORD_WINDOW','-fopenmp',
                        '-I',str(base/'research/verification'),str(cpp),'-lgmpxx','-lgmp','-o',str(binary)],check=True)
        out = subprocess.check_output([str(binary)],input=argv,text=True)
        assert list(map(int,out.split()))==small
        lean = tmp/'AnchorSamples.lean'
        lean.write_text('import StrongRudin.Anchor\nopen StrongRudin.Anchor\n' + ''.join(
            f'#eval (scan {q} {b}, check {q} {b})\n' for q,b in rows))
        results = subprocess.check_output(['lake','env','lean',str(lean)],cwd=base/'lean',text=True)
        expected = [f'({str(a).lower()}, {str(bool(b)).lower()})' for a,b in zip(scan,want)]
        assert results.splitlines()==expected, (results,expected)
    print('Passed',len(cases),'signed and dilated examples in both C++ builds and the Python block scan.')
    print('The Lean scan agrees for the original k >= 13 test.')
    print('Before the step checks,',sum(scan),'scans accept and',len(cases)-sum(scan),'reject.')

if __name__=='__main__':
    run()
