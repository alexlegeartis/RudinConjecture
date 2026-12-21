"""Independent diagnostics. No assumptions about missing C++ or Lean coverage."""
from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import re,sys,hashlib,ast

if not __debug__:
    raise SystemExit('Run with assertions enabled')
text=Path(__file__).with_name("WindowTests.lean").read_text()
rows=ast.literal_eval(text.split('def archive : List (List Nat) := ')[1].split('theorem size')[0].strip())
marks=ast.literal_eval(text.split('def marks : List (List Nat) :=')[1].split('/--')[0].strip())
assert len(set(map(tuple,rows))) == len(rows) == 288
assert len(marks)==9
csv=''.join(','.join(map(str,w))+'\n' for w in rows).encode()
assert hashlib.sha256(csv).hexdigest()=='e97e1a58df09e7e79117322644a304587e933e57b219928d6aed3c889368b3eb'
if len(sys.argv)==2:
    old=Path(sys.argv[1]).read_text()
    assert rows == [list(map(int,r.split(','))) for r in re.findall(r'⟨\[(0,[\d,]+)\], ',old)]
    print('Offsets agree with the specified archive.')
def marked(w,base=0):
    return [m for m in marks if base+len(m)<=20 and
        [x-w[base] for x in w[base+1:base+1+len(m)]]==m]
shifts=[]
for k,w in enumerate(rows):
    assert w[0]==0 and len(w)==21 and all(w[i-1]<w[i]<=101*i for i in range(1,21))
    assert not marked(w)
    assert max(96*i-z for i,z in enumerate(w))<=600
    if all(w[i]<96*i for i in range(1,21)):
        v=min(101*t-w[t] for t in range(1,20))
        s=next(t for t in range(1,20) if marked(w,t) and 101*t-w[t]==v)
        shifts.append((k,s))
        print('Archive index (zero-based), shift, mark:',k,s,marked(w,s))
assert len(shifts)==9
print('Return or shift',len(rows)-len(shifts),len(shifts))
print('Max. initial gain',max(96*i-z for w in rows for i,z in enumerate(w)))
# Additional cross-check of the alternative separation argument.
for s in range(1,19):
    assert not {tuple(w[:21-s]) for w in rows} & {tuple(z-w[s] for z in w[s:]) for w in rows}

# Count the union of all possible final-word obligations, before any quartet veto.
# For an upper bound two of the nine marks are relaxed to their first two offsets.
pairs={tuple(v[:2]) for v in marks}
def remaining(avoidDense,avoidFast,avoidMarked,h=20):
    states={(0,True):1}
    for i in range(1,h+1):
        nxt=defaultdict(int)
        prefix=[0,0]
        for m in range(101*i+1):
            if not (avoidDense and m+600<96*i):
                for flag in (False,True):
                    v=prefix[flag]
                    if i==2 and avoidMarked:
                        v-=sum(states.get((a,flag),0) for a,b in pairs if b==m)
                    assert v>=0
                    nxt[m,flag and m<96*i]+=v
            for flag in (False,True):
                prefix[flag]+=states.get((m,flag),0)
        states=nxt
    return sum(v for (m,fast),v in states.items() if not (fast and avoidFast))

N=remaining(False,False,False)
print('All nominal lists',N)
for k in ((1,0,0),(0,1,0),(0,0,1),(1,1,1)):
    T=N-remaining(*k)
    print('Events dense, fast, marked pair',k,T,round(100*T/N,6),'%')
for h in range(2,7):
    allp=remaining(False,False,False,h)
    live=allp-remaining(False,True,True,h)
    print('Fast or marked prefixes',h+1,'hits',live,'of',allp,round(100*live/allp,4),'%')

# Positions, not square roots. This example refutes a local strengthening of
# the independent RepeatedDistance lemma using only elementary span constraints.
example=[0,52,216,278,362,443,553,654,726,825,925,1034,1119,1211,1274,1424,1453,1561,1709,1805,1826,1975,2011,2153,2214,2334,2390,2531,2612,2691,2755,2893,2998,3073,3187,3290,3388,3406,3543,3651,3741,3807,3953,4015,4100,4230,4269,4355,4443,4579,4676,4723,4829,4899,5001,5159,5243,5276,5442,5511,5571,5676,5776,5837,5976,6048,6107,6225,6355,6446,6533,6636,6670,6792,6850,7021,7044,7134,7300,7356,7484,7582,7599,7761,7807,7887,8018,8138,8162,8289,8358,8491,8530,8632,8731,8887,8900,9040,9146,9254,9337,9411,9515,9620,9643,9741,9832,9958,10074,10168,10234,10330,10409,10541,10656,10741,10790,10931,10975,11068,11169,11287,11325,11420,11547,11615,11734,11786,11938,11995,12092,12235,12334,12409,12515,12582,12704,12747,12868,12916,13067,13131,13217,13308,13438,13492,13626,13706,13806,13877,13935,14032,14193,14223,14380,14473,14488,14604,14683,14766,14925,14966,15083,15184,15290,15382,15446,15534,15615,15743,15830,15907,16003,16152,16179,16255,16399,16485,16601,16669,16740,16883,16953,17007,17139,17214,17298,17415,17494,17641,17703,17804,17869,17965,18096,18154,18237,18330,18468,18518,18603,18676,18824,18870,19014,19124,19154,19305,19371,19428,19528,19687,19771,19811,19953,19982,20096,20217,20330,20432,20477,20571,20690,20729,20822,20984,21070,21174,21246,21310,21401,21484,21601,21729,21788,21869,21992,22061,22167,22277,22335,22436,22556,22630,22707,22799,22908,22990]
def record(k):
    return (3*(k-1)+(1 if k%2 else 2))**2//24
assert len(example)==248 and example[0]==0 and example[-1]<=record(248)
S=set(example)
for i,x in enumerate(example):
    for j in range(i):
        assert x>example[j]
        d=x-example[j]
        assert not (x-2*d in S and x-3*d in S)
        if 5<=i-j+1<248:
            assert d>record(i-j+1)
    band=[y for y in example[:i+1] if x-y<=2020]
    diffs=[v-u for u,v in combinations(band,2)]
    assert len(diffs)==len(set(diffs))
many=Counter(example[j]-example[i] for i in range(248) for j in range(i+1,min(248,i+5)))
assert any(d<=384 and c>=3 for d,c in many.items())
print('Position-only counterexample to localization within 2020 checked.')
