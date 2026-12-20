#!/usr/bin/env python3
"""Check the 21-hit leaves in Lean core and replay the chosen quartets in C++.
Compare with the full export if present. This never enumerates all windows.
"""
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess


def records(base):
    source = (base/'lean/StrongRudin/Leaves.lean').read_text()
    pattern = r'^  ⟨\[([\d,]+)\], \(([\d,]+)\), \(([\d,]+)\)⟩[,\]]'
    for field in re.findall(pattern, source, flags=re.M):
        xs, q, shape = (tuple(map(int,s.split(','))) for s in field)
        assert len(xs) == 21 and xs[0] == 0 and tuple(sorted(set(xs))) == xs
        assert all(x <= 101*i for i,x in enumerate(xs))
        assert len(q) == 4 and set(q) <= set(xs) and tuple(sorted(set(q))) == q
        b,c,d = (x-q[0] for x in q[1:])
        assert gcd(gcd(b,c),d) == 1
        assert shape == min((b,c,d),(d-c,d-b,d))
        assert shape[0] > 64 and d > 1212
        yield xs + q, shape


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    base = Path(__file__).resolve().parents[1]
    rows, shapes = zip(*records(base))
    assert len(rows) == 288 and tuple(sorted(rows)) == rows
    assert len(set(r[:21] for r in rows)) == len(rows)
    saved = base/'research/.build/spectral-witnesses.txt'
    if saved.exists():
        actual = tuple(tuple(map(int,s.split())) for s in saved.read_text().splitlines())
        assert actual == rows
        print("The full search export matches every listed offset and witness.")
    else:
        print("No full export present. Checking only the recorded leaves.")
    with TemporaryDirectory() as folder:
        # Compile the exact modules used by the theorem, without Mathlib.
        lean = Path(subprocess.check_output(['lean','--print-prefix'],
                     cwd=base/'lean',text=True).strip())/'bin/lean'
        src = Path(folder)/'StrongRudin'
        src.mkdir()
        for name in ('Checker','Witness','Leaves'):
            f = src/(name+'.lean')
            shutil.copyfile(base/'lean/StrongRudin'/f.name,f)
            subprocess.run([str(lean),'-DautoImplicit=false','-DwarningAsError=true',
                            '-o',str(f.with_suffix('.olean')),str(f)],cwd=folder,
                           env=dict(os.environ,LEAN_PATH=folder),check=True)
        print("Lean kernel checked the recorded leaves and the conditional closing lemma.")
        cpp = Path(folder)/'verify.cpp'
        cpp.write_text(r'''#include "quartet.hpp"
int main() {
  init();
  Stats st;
  int b,c,d;
  while (cin >> b >> c >> d) {
    if (!forbidden(Quart(b,c,d),st)) return 1;
  }
  cout << st.success << "\n";
}
''')
        binary = Path(folder)/'verify'
        subprocess.run(['g++','-O2','-std=c++17','-DSPECTRAL_WINDOW','-fopenmp',
                        '-I',str(base/'research/verification'),str(cpp),'-lgmpxx','-lgmp',
                        '-o',str(binary)],check=True)
        inp = ''.join(f'{b} {c} {d}\n' for b,c,d in shapes)
        result = subprocess.check_output([str(binary)],input=inp,text=True)
        assert int(result)==len(rows)
    print('Checked',len(rows),'lists with',len(set(shapes)),'distinct forbidden shapes in C++.')


if __name__ == '__main__':
    main()
