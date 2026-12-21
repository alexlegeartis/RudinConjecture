from hashlib import sha256
import json,lzma,sys
from pathlib import Path
raw=lzma.decompress(Path(sys.argv[1]).read_bytes())
assert sha256(raw).hexdigest() == '14a7b63ee7e5a859008e5559300e853cee2ef5cd29684fb3e8c5b6d8927ead10'
D=json.loads(raw)
assert len(D)==662 and [k for k,_ in D]==sorted({k for k,_ in D})
packed=json.loads(lzma.decompress(Path(sys.argv[2]).read_bytes()))
pairs=[(1024*b+c,int(m,16)) for b,c,m in packed['rows']]
assert [k for k,_ in D]==[k for k,_ in pairs]
print('import Sibling302')
print('namespace StrongRudin.Search.ForwardDegree.Sibling302')
print('set_option exponentiation.threshold 4096')
print('set_option maxRecDepth 50000')
print('set_option maxHeartbeats 50000000')
print('set_option Elab.async false')
defs=[]
def tree(lo,hi):
    if lo>=hi:return "CutTree.empty"
    m=(lo+hi)//2; k,v=D[m]
    term=f"(CutTree.node {k} {hex(v)} {tree(lo,m)} {tree(m+1,hi)})"
    if 7<=hi-lo<=14:
        d=f"oraclePart{lo}"
        defs.append(f"def {d} : CutTree := {term}")
        return d
    return term
lit=tree(0,len(D))
for d in defs:print(d)
print(f'def oracle302 : CutTree := {lit}')
print('def archived302 (b c : Nat) := (2^809-1) ^^^ cutAt oracle302 (1024*b+c)')
checks=[]
def proof(lo,hi):
    if lo>=hi:return
    if 7<=hi-lo<=14:
        h=f'checkedChunk{lo}'
        print(f'private theorem {h} : verifyTree archived302 rowChunk{lo} = true := by decide +kernel')
        checks.append(h)
        return
    m=(lo+hi)//2
    k,raw=pairs[m]
    h=f'checkedNode{m}'
    print(f'private theorem {h} : ((archived302 ({k}/1024) ({k}%1024) &&& {raw}) == 0) = true := by decide +kernel')
    checks.append(h)
    proof(lo,m); proof(m+1,hi)
proof(0,len(D))
print('theorem archived302_checked : verifyRaw archived302 = true := by')
print('  simp only [verifyRaw,literals,verifyTree,'+', '.join(checks)+',Bool.and_self]')
print('#print axioms archived302_checked')
print('end StrongRudin.Search.ForwardDegree.Sibling302')
