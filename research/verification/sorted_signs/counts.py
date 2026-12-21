"""Small independent counts. No elliptic arithmetic or branch search."""
from pathlib import Path
import ast, re, sys
from hashlib import sha256
from math import comb

def count(n, stride):
    prev = [1]
    for i in range(1,n+1):
        ways = [0]
        partial = 0
        for j in range(1, i*stride+1):
            partial += prev[j-1] if j<=len(prev) else 0
            ways.append(partial)
        prev = ways
    total = sum(prev)
    assert (n+1)*total == comb(stride*(n+1),n)
    return total

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
for n in [3, 20]:
    big, small = count(n,101), count(n,90)
    print(f'{n+1} positions with initial zero: {big} -> {small} ({small/big:.5%})')
text = Path(__file__).with_name("Archive90.lean").read_text()
rows = ast.literal_eval(text.split("def archive : List (List Nat) := ")[1].split("def fits")[0].strip())
assert len(set(map(tuple,rows))) == len(rows) == 288
assert all(len(w)==21 and w[0]==0 and all(a<b for a,b in zip(w,w[1:])) for w in rows)
digest = sha256(''.join(','.join(map(str,v))+'\n' for v in rows).encode()).hexdigest()
assert digest=='e97e1a58df09e7e79117322644a304587e933e57b219928d6aed3c889368b3eb'
print("Archive SHA-256:",digest)
if len(sys.argv)>1:
    old=Path(sys.argv[1]).read_text()
    assert rows == [list(map(int,r.split(','))) for r in re.findall(r'⟨\[(0,[\d,]+)\], ',old)]
    print('Exact match with supplied Leaves.lean')
for s in [101,91,90]:
    good=[v for v in rows if all(x<=i*s for i,x in enumerate(v))]
    print("Historical rows fitting",s,len(good))
    if len(good)==1: print("Sole survivor:",good[0])
