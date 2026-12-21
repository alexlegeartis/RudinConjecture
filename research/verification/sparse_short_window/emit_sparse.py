import math,hashlib,itertools,collections
from pathlib import Path
import sys,lzma
# Read the frozen exporter output from the repository or its uncompressed bytes.
path=Path(sys.argv[1])
raw=lzma.decompress(path.read_bytes()) if path.suffix=='.xz' else path.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="089cba5eb65eedb2a62b161aa8a1a545e8de9cdb0d914c4770226927eb5cf613"
cuts=collections.defaultdict(list)
keys={}
for d in range(3,97):
    for c in range(2,d):
        for b in range(1,c):
            i,j=min((b,c),(d-c,d-b))
            g=math.gcd(i,j,d)
            k=(i//g,j//g,d//g)
            if raw[(k[2]*97+k[1])*97+k[0]]:
                cuts[k].append((b,c,d));keys[(b,c,d)]=k
cases=[(5,7,22),(6,12,22),(7,15,22),(8,22,22),(9,96,12)]
def solve(S,case=cases):
    r=[[0]*97 for _ in range(97)]
    for k in S:
        for b,c,d in cuts[k]:r[b][c]|=1<<d
    stats=[]
    def go(P,L,v):
        nonlocal t
        t+=1
        h=len(P)
        if h==L:return P
        z=v
        for j in range(L-1,h-1,-1):
            z&=(1<<(s*j+1))-1
            if not z:return
            if j>h:z&=(1<<(z.bit_length()-1))-1
        while z:
            x=z.bit_length()-1;z^=1<<x
            w=v&(-2<<x)
            for a,b in itertools.combinations(P,2):
                w&=~(r[b-a][x-a]<<a)
            q=go(P+[x],L,w)
            if q:return q
    for L,d,s in case:
        t=0
        witness=go([0],L,(1<<(d+1))-2)
        stats.append(t)
        if witness:return witness,stats
    return None,stats

A0=(1,2,3); A1=(1,2,11)
assert len(cuts)==24787 and A0 not in cuts and A1 in cuts
# The Fermat theorem covers A0. A1 is intentionally always admissible.
cuts[A0]=[(i,2*i,3*i) for i in range(1,33)]
for t in cuts[A0]:keys[t]=A0
def select(N=7, score=lambda k:(k[2],k[0],k[1]),S0=()):
    r=[[0]*97 for _ in range(97)]
    chosen=set()
    def add(k):
        if k in chosen:return
        chosen.add(k)
        for b,c,d in cuts[k]:r[b][c]|=1<<d
    for k in S0:add(k)
    def go(P,L,v):
        nonlocal t
        t+=1
        h=len(P)
        if h>=min(N,L):
            best=None
            for a,b,c,d in itertools.combinations(P,4):
                k=keys.get((b-a,c-a,d-a))
                if k is None or k==A1:continue
                if k in chosen:return
                if best is None or score(k)<score(best):best=k
            if best:
                add(best);return
            assert h<L,P
        z=v
        for j in range(L-1,h-1,-1):
            z&=(1<<(s*j+1))-1
            if not z:return
            if j>h:z&=(1<<(z.bit_length()-1))-1
        while z:
            x=z.bit_length()-1;z^=1<<x
            w=v&(-2<<x)
            for a,b in itertools.combinations(P,2):
                w&=~(r[b-a][x-a]<<a)
            go(P+[x],L,w)
    sizes=[]
    for L,d,s in cases:
        t=0
        go([0],L,(1<<(d+1))-2)
        sizes.append((t,len(chosen)))
    return chosen,sizes

from sys import stderr
seed5=((1,2,3),(1,2,4),(1,2,6),(1,3,5),(1,4,6),(2,3,6))
S,tr=select(9,S0=seed5)
assert not solve(S)[0] and A1 not in S
assert len(S)==4774 and A0 in S
assert all(k==A0 or raw[(k[2]*97+k[1])*97+k[0]] for k in S)
print('keys',len(S),'walk statistics',tr,solve(S),file=stderr)
print('span counts',[(d,sum(k[2]<=d for k in S),sum(d//k[2] for k in S)) for d in (7,12,15,22,26,35,40,51,96)],file=stderr)
print('bits',sum(len(cuts[k]) for k in S),file=stderr)
if len(sys.argv)>2:
    with Path(sys.argv[2]).open('w') as f:
        print('b,c,d,maxScale96,maxScale51,source',file=f)
        for b,c,d in sorted(S,key=lambda k:(k[2],k[0],k[1])):
            print(b,c,d,96//d,51//d,'Fermat0123' if (b,c,d)==A0 else 'unproved',sep=',',file=f)
def emit():
    masks=[0]*97
    for c in range(2,96):
        masks[c]=sum(1<<(97*b+d) for b in range(1,c) for d in range(c+1,97) if keys.get((b,c,d)) not in S)
    def tree(i, j):
        if i == j:
            return hex(masks[i])
        k = (i+j)//2
        return f"(if c ≤ {k} then {tree(i,k)} else {tree(k+1,j)})"

    def case(row, i):
        return f"walk {row} 12 7 [{i},0] (2^97-2^{i+1})"

    # Only the first choice is split into lemmas, to limit kernel memory.
    # Definitional equality checks that these are exactly all branches.
    cases = range(1, 13)
    print("import StrongRudin.Checker\nnamespace StrongRudin.Search.ShortPlan")
    print("set_option maxRecDepth 100000\nset_option maxHeartbeats 50000000")
    print("def cols (c : Nat) : Nat :=\n  " + tree(0, 96))
    print("def table (b c : Nat) : Nat := (cols c >>> (97*b)) &&& (2^97-1)")
    print("theorem splitFirst (t : Rows)")
    rhs = "true"
    for i in cases:
        print(f"    (h{i} : {case('t',i)} = true)")
        rhs = f"({case('t',i)} && {rhs})"
    print("    : check t 12 8 = true := by")
    print("  change " + rhs + " = true")
    print("  rw [" + ", ".join(f"h{i}" for i in cases) + "]\n  rfl")
    for i in cases:
        print(f"theorem pass{i} : {case('table',i)} = true := by decide +kernel")
    print("theorem small_pass : check table 12 8 = true := splitFirst table",
          *(f"pass{i}" for i in cases))

    for n,D,s in [(5,7,22),(6,12,22),(7,15,22),(8,22,22)]:
        print(f"theorem record{n} : walk table 22 {n-1} [0] (2^{D+1}-2) = true := by decide +kernel")
        print(f"#print axioms record{n}")
    print("""theorem keep01211 :
    ∀ u : Fin 9, 0<u.val → (table u.val (2*u.val)).testBit (11*u.val) = true ∧
      (table (9*u.val) (10*u.val)).testBit (11*u.val) = true := by decide +kernel
#print axioms keep01211
#print axioms small_pass
end StrongRudin.Search.ShortPlan""")
emit()
