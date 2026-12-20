#!/usr/bin/env python3
"""Compare packed searches with direct enumeration of complete lists."""
from itertools import combinations
from math import gcd
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

base = Path(__file__).resolve().parents[1]


def keep(a, b, c, d, seed):
    x, y, z = b-a, c-a, d-a
    g = gcd(x, y, z)
    x, y = min((x, y), (z-y, z-x))
    return (x//g + 3*(y//g) + 5*(z//g) + seed) % 11 < seed


def brute(candidates, last, stride, seed):
    return not any(all(x <= i*stride for i,x in enumerate(tail,1))
                   and all(keep(*q,seed) for q in combinations((0,)+tail,4))
                   for tail in combinations(candidates,last))


def main():
    src = ["""import StrongRudin.Checker
open StrongRudin.Search
def row (seed cap b c : Nat) : Nat :=
  (List.range (cap+1)).foldl (fun z d =>
    let (i,j,k) := key b c d
    if c < d ∧ (i+3*j+5*k+seed)%11 < seed then z ||| (2^d) else z) 0
-- Of 1,2,3,9,10, positions 9 and 3 are needed for the last two hits.
example : choices 3 1 2 (2+4+8+512+1024) = 6 := by decide +kernel
-- Enough slots in total, but only one at or below the second bound.
example : choices 3 1 2 (4+128+256+512) = 0 := by decide +kernel
example : bits (fun _ => true) 0 1 = false := by decide
example : bits (fun _ => false) 3 0 = true := by decide
example : check (fun _ _ => 0) 2 3 = true := by decide
example : check (fun _ _ => 127) 2 3 = false := by decide"""]
    want = []
    for last in range(7):
        for stride in (0,1,2):
            bound = stride*last
            for seed in range(12):
                want.append(str(brute(range(1,bound+1),last,stride,seed)).lower())
                src.append(f'#eval check (row {seed} {bound}) {stride} {last}')
    # Straddle the 64-bit boundary, exercise both cutoffs and test the
    # same restricted candidate set in the two C++ builds.
    cuts = [1,2,5,11,12,13,24,25,48,60,63,64,65,71,72,96]
    bits = sum(1 << c for c in cuts)
    extra = {12: [], 101: []}
    for stride in extra:
        for seed in range(12):
            for last in (3,4,5,6,7,8):
                # Record masks impose only the span. Here that span is 96.
                cap = 96 if stride == 12 and last < 8 else stride
                extra[stride].append(str(brute(cuts,last,cap,seed)).lower())
                src.append(f'#eval walk (row {seed} 96) {cap} {last} [0] {bits}')
    with TemporaryDirectory() as folder:
        path = Path(folder)/'Exhaustion.lean'
        path.write_text('\n'.join(src)+'\n')
        out = subprocess.run(['lake','env','lean',str(path)],cwd=base/'lean',
                             stdout=subprocess.PIPE,text=True)
        assert out.returncode == 0, out.stdout
        assert out.stdout.splitlines() == want+extra[12]+extra[101]
        cpp = Path(folder)/'compare.cpp'
        cpp.write_text(r'''#define main verifier_main
#include "rank_window.cpp"
#undef main
int main() {
  static_assert(W >= 96);
  for (int s=0; s<=11; ++s) {
    allow.assign(97*97, Row{});
    for(int b=1; b<96; ++b) for(int c=b+1; c<96; ++c)
      for(int d=c+1; d<=96; ++d) {
        int g=gcd(b,gcd(c,d)), x=b, y=c;
        if(b+c>d) x=d-c, y=d-b;
        if((x/g+3*(y/g)+5*(d/g)+s)%11<s) allow[at(b,c)].insert(d);
      }
    for(int r=3;r<=8;++r) {
      Search search;
      search.s[0]=0;
      search.target=r+1;
      Row v{};
      for(int i : {1,2,5,11,12,13,24,25,48,60,63,64,65,71,72,96}) v.insert(i);
      cout << boolalpha << !search.rec(v,1) << "\n";
    }
  }
}
''')
        for flags in (['-DEARLY_WINDOW','-DRECORD_WINDOW'],['-DSPECTRAL_WINDOW']):
            exe = Path(folder)/'compare'
            inc = base/'research/verification'
            subprocess.run(['g++','-std=c++17','-O2','-fopenmp',*flags,'-I',str(inc),str(cpp),
                            '-lgmpxx','-lgmp','-o',str(exe)],check=True)
            out = subprocess.check_output([str(exe)],text=True)
            assert out.splitlines() == extra[12 if '-DRECORD_WINDOW' in flags else 101]
    print('Lean, C++ and direct enumeration agree on',sum(map(len,extra.values())),'boundary tests.')
    print('Kernel examples passed. Complete-list enumeration agrees on',len(want),'small searches.')
    print(want.count('true'),'empty and',want.count('false'),'nonempty.')


if __name__ == '__main__':
    main()
