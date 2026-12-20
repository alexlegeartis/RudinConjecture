#!/usr/bin/env python3
"""Compare the reference checker to enumeration of whole lists.
Use after bash lean/tools/verify-strong.sh. No C++ search result is assumed.
"""
from itertools import combinations
from math import gcd
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def brute(last, limits, s):
    for tail in combinations(range(1, limits[last]+1), last):
        xs = (0,) + tail
        if any(x > cap for x, cap in zip(xs, limits)):
            continue
        if all((a + 3*b + 5*c + 7*d + s) % 11 < s % 12
               for a,b,c,d in combinations(xs, 4)):
            return False
    return True


def main():
    src = ['import StrongRudin.Search', 'open StrongRudin.Search',
           'def tst (s : Nat) : Test := fun a b c d =>',
           '  decide ((a + 3*b + 5*c + 7*d + s) % 11 < s % 12)',
           'example : check (tst 0) (fun _ => 5) 3 = true := by decide',
           'example : check (tst 11) (fun i => 2*i) 4 = false := by decide']
    # A postponed quartet can close a complete list only if the four
    # selected entries are present, increasing, and the table rejects it.
    for s, q, expected in [(0,(0,101,353,1401),True), (11,(0,101,353,1401),False),
                           (0,(0,101,355,1401),False), (0,(0,353,101,1401),False)]:
        src.append(f'example : empty (tst {s}) (fun _ => {q}) (fun _ => 1500) 3 '
                   f'[0] [101,353,1401] = {str(expected).lower()} := by decide')
    want = []
    for last in (0,1,2,3,4,5,6):
        for limit, f in [('fun _ => 5', lambda i: 5),
                         ('fun i => 2*i', lambda i: 2*i),
                         ('fun i => if i = 2 then 1 else 7', lambda i: 1 if i == 2 else 7)]:
            limits = [f(i) for i in range(last+1)]
            for s in range(12):
                result = brute(last, limits, s)
                src.append(f'#eval check (tst {s}) ({limit}) {last}')
                want.append(str(result).lower())
    # Compare exactly the same small shape predicate on C++ bit sets,
    # the normalized Lean lookup and direct combinations in Python.
    cuts = [1,2,5,11,63,64,65,71,127,128,129,154,155]
    def keep(a,b,c,d,s):
        x,y,z = b-a,c-a,d-a
        g = gcd(gcd(x,y),z)
        x,y,z = min((x,y,z),(z-y,z-x,z))
        return (x//g + 3*(y//g) + 5*(z//g) + s) % 11 < s
    src.append('def keep (s : Nat) (t : Shape) : Bool := decide ((t.1+3*t.2.1+5*t.2.2+s)%11 < s)')
    extra = []
    for s in range(12):
        for last in (3,4,5,6):
            empty = not any(all(keep(*q,s) for q in combinations((0,)+tail,4))
                            for tail in combinations(cuts,last))
            extra.append(str(empty).lower())
            src.append(f'#eval empty (lookup (keep {s})) (fun _ => (0,0,0,0)) (fun _ => 155) {last} [0] {cuts}')
    with TemporaryDirectory() as folder:
        path = Path(folder)/'Exhaustion.lean'
        path.write_text('\n'.join(src)+'\n')
        out = subprocess.run(['lake','env','lean',str(path)],
                             cwd=Path(__file__).resolve().parents[1]/'lean',
                             stdout=subprocess.PIPE, text=True)
        assert out.returncode == 0, out.stdout
        assert out.stdout.splitlines() == want+extra
        cpp = Path(folder)/'compare.cpp'
        cpp.write_text(r'''#define main verifier_main
#include "rank_window.cpp"
#undef main
int main() {
#ifdef RECORD_WINDOW
  static_assert(W == 155);
  for (int s=0; s<=11; ++s) {
    allow.assign((W+1)*(W+1), Row{});
    for(int b=1; b<W; ++b) for(int c=b+1; c<W; ++c)
      for(int d=c+1; d<=W; ++d) {
        int g=gcd(b,gcd(c,d)), x=b, y=c;
        if(b+c>d) x=d-c, y=d-b;
        if((x/g+3*(y/g)+5*(d/g)+s)%11<s) allow[at(b,c)].insert(d);
      }
    for(int r=3;r<=6;++r) {
      Search search;
      search.s[0]=0;
      search.target=r+1;
      Row v{};
      for(int i : {1,2,5,11,63,64,65,71,127,128,129,154,155}) v.insert(i);
      cout << boolalpha << !search.rec(v,1) << "\n";
    }
  }
#else
  // This list passes the reduced preliminary table. It must be rejected
  // by a deferred quartet even if no table is loaded.
  init();
  Search search;
  const int xs[] = {0,1,13,59,136,260,357,430,552,596,651,738,1140,1190,
                    1267,1387,1541,1673,1688,1905,1921};
  static_assert(sizeof(xs)/sizeof(int)==K);
  copy(xs,xs+K,search.s);
  assert(!search.finish() && search.extra.success==1);
  cout << search.extra.count << "\n";
#endif
}
''')
        for flags in (['-DEARLY_WINDOW','-DRECORD_WINDOW'],['-DSPECTRAL_WINDOW']):
            exe = Path(folder)/'compare'
            inc = Path(__file__).resolve().parents[1]/'research/verification'
            subprocess.run(['g++','-std=c++17','-O2','-fopenmp',*flags,'-I',str(inc),str(cpp),
                            '-lgmpxx','-lgmp','-o',str(exe)],check=True)
            out = subprocess.check_output([str(exe)],text=True)
            if '-DRECORD_WINDOW' in flags:
                assert out.splitlines() == extra
            else:
                print('Deferred witness found after',int(out),'tests on a surviving 21-hit pattern.')
    print('Lean, C++ and direct enumeration agree on',len(extra),'tests across word boundaries.')
    print('Kernel examples passed. Complete-list enumeration agrees on',len(want),'small searches.')
    print(want.count('true'),'empty and',want.count('false'),'nonempty.')


if __name__ == '__main__':
    main()
