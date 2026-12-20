from itertools import product
from fractions import Fraction as Q

def typemod(m, R):
    return {0,R%m,-R%m}

triples=equal=0
for p, max_e in [(2,11),(3,7),(5,5),(7,4),(11,3),(13,3),(17,3)]:
    for e in range(1,max_e+1):
        q=p**e
        if p==2 and e==1: continue
        m=q//2 if p==2 else q
        for r in range(1,m,p):
            T=typemod(m,2*r)
            for u,v,w in product(T,repeat=3):
                s,t=u-v,u-w
                F=s*t*(s-t)*(s+t)*(2*s-t)*(s-2*t)
                assert F%m==0
                triples+=1
                if (u+w-2*v)%m==0:
                    assert (6*v*s)%m==0
                    equal+=1
# Lift from q/2 to q when q is a power of 2, including parity.
for e in range(1,13):
    q=2**e
    m=max(1,q//2)
    r=1
    T=typemod(m,2*r)
    # Actual increments are even for even q.
    U=[x for x in range(0,q,2) if x%m in T]
    for v in U:
        for u in U:
            w=(2*v-u)%q
            if w in U:
                assert (6*v*(u-v))%q==0,(e,u,v,w)
                equal+=1
assert Q(5,2)*(Q(32,33)-Q(1,8)) >2
assert 8**2*Q(2,5)<Q(51,10)**2 and Q(51,10)+Q(1,256)<6
# 16 B^6 / q when A=2 q^(11/9) M and d <= 6 sqrt M
assert 16*Q(3,2)**6/2**9 <1
assert (3**9)<(151**2)
assert (3*3*3)<6**2
print(triples,'local resultant cases;',equal,'AP divisibility cases; all endpoint constants exact')
