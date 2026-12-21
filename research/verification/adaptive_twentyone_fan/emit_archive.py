"""Emit split kernel checks for the exact archived C++ row export."""
from hashlib import sha256
import json
from pathlib import Path
import sys

thin, _ = json.loads(Path(sys.argv[1]).read_bytes())
data = Path(sys.argv[2]).read_bytes()
assert sha256(data).hexdigest() == '4da996e81f12384a633317e8abee6f19fbb5f6b04307bdebd1bd357008be4c56'
rows, _ = json.loads(data)
stored = {1024*b+c: w for b,c,w in rows}
keys = sorted(1024*b+c for b,c,_ in thin)
assert len(keys) == len(set(keys)) == 409
pairs = [(k, stored[k]) for k in keys]

def tree(i, j):
    if i == j:
        k, v = pairs[i]
        return f'(if n == {k} then {hex(v)} else 0)'
    h = (i+j)//2
    return f'(if Nat.ble n {pairs[h][0]} then {tree(i,h)} else {tree(h+1,j)})'

print('import ForwardFanSupportBridge')
print('namespace StrongRudin.Search.ForwardDegree')
print('set_option maxRecDepth 30000')
print('set_option maxHeartbeats 20000000')
print('set_option Elab.async false')
print('set_option exponentiation.threshold 4096')
print('def oracleZeros (n : Nat) : Nat := '+tree(0,len(pairs)-1))
print('def archived (b c : Nat) := (2^2021-1) ^^^ oracleZeros (1024*b+c)')
print('def rowOK (n : Nat) : Bool := (archived (n/1024) (n%1024) &&& sparse n) == 0')
parts = [keys[i:i+16] for i in range(0,len(keys),16)]
for i, part in enumerate(parts):
    print(f'def part{i} : List Nat := {part}')
    print(f'theorem part{i}_ok : part{i}.all rowOK = true := by decide +kernel')
names = ', '.join(f'part{i}' for i in range(len(parts)))
proofs = ', '.join(f'part{i}_ok' for i in range(len(parts)))
print(f'def parts : List (List Nat) := [{names}]')
print('set_option maxRecDepth 160000 in')
print('theorem required_parts : required = parts.flatten := by decide +kernel')
print('theorem archived_check : checkRequired archived = true := by')
print('  change required.all rowOK = true')
print('  rw [required_parts, List.all_flatten]')
print(f'  simp only [parts,List.all_cons,List.all_nil,{proofs},Bool.and_self]')
print('theorem archived_raw : RawComparisons archived := raw_of_checkRequired archived_check')
print('#print axioms archived_check')
print('#print axioms archived_raw')
print('end StrongRudin.Search.ForwardDegree')
