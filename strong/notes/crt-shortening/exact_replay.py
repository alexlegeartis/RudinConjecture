from collections import Counter,defaultdict
from itertools import combinations
from math import comb,gcd,prod
from random import Random

def primepowers(q):
    out=[]
    d=2
    while d*d<=q:
        pe=1
        while q%d==0: pe*=d; q//=d
        if pe>1: out.append(pe)
        d+=1
    if q>1: out.append(q)
    return out

def audit(q,roots):
    g=gcd(2,q); Q=q//g
    ps=sorted(primepowers(Q),reverse=True)
    a=roots[0]**2; width=roots[-1]-roots[0]; H=(roots[-1]**2-a)//q
    assert width**2<=q*H
    assert prod(ps)==Q and gcd(a,q)==1
    labels=[]
    for r in roots:
        sr=tuple(0 if (r-roots[0])%p==0 else 1 for p in ps)
        assert all((r-((-1)**v)*roots[0])%p==0 for p,v in zip(ps,sr))
        labels.append(sr)
    for s in range(len(ps)+1):
        groups=defaultdict(list)
        for t in labels: groups[t[:s]].append(t)
        pack=max(groups.values(),key=len); h=len(pack); M=prod(ps[:s]); B=Q//M
        assert h*2**s>=len(roots)
        dprod=1
        for u,v in combinations(pack,2):
            agree=prod(p for i,p in enumerate(ps) if u[i]==v[i])
            dprod*=Q//agree
        assert dprod<=B**(h*h//4)
        assert dprod*width**comb(h,2)>=Q**comb(h,2)
        if M>g*H:
            # Integer exponentiation of (h−1)log(Q M/W²)≤log(Q/M).
            assert (Q*M)**(h-1) <= B * width**(2*(h-1))
    return len(ps)+1

count=0
for q in range(1,151):
    groups=defaultdict(list)
    for r in range(380):
        if gcd(r,q)==1: groups[r*r%q].append(r)
    for R in groups.values():
        for k in range(2,min(len(R),9)+1):
            count+=audit(q,R[:k])
rng=Random(1815)
for ps in ([2,3,5,7,11,13], [3,5,7,11,13,17,19], [4,9,25,7,11]):
    q=prod(ps)
    for _ in range(50):
        while gcd((base:=rng.randrange(1,q)),q)!=1: pass
        roots=[]
        for mask in range(1<<len(ps)):
            r=sum((1 if mask>>i&1 else -1)*base*(q//p)*pow(q//p,-1,p)
                  for i,p in enumerate(ps))%q
            roots.append(r)
        roots=sorted(set(roots)); assert all(r*r%q==base*base%q for r in roots)
        for k in (3,7,12):
            j=min(len(roots)-k,rng.randrange(len(roots)))
            count+=audit(q,roots[j:j+k])
print(count,'exact weighted-shortening checks')
