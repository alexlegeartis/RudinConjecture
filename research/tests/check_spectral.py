#!/usr/bin/env python3
"""Rational checks for the spectral reduction. Standard Python 3, no input.
This does not check the spectral theorem or the elliptic-curve verifier.
All computations that decide an inequality use integers and Fractions.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, gcd, prod

if not __debug__:
    raise SystemExit("Run without -O")
D = 10**13

def series(a,b):
    x = F(a-b,a+b)
    assert 0 <= x <= F(1,3)
    return 2*sum(x**j / j for j in range(1,45,2))
LOG2 = series(2,1)
@lru_cache(None)
def lo(a,b=1):
    assert 0 < b <= a < 2**64
    k=(a//b).bit_length()-1
    # omitted error < 65*3/3^45 < 10^-13
    assert 65*3*D < 3**45
    return F(int(D*(k*LOG2+series(a,b<<k))),D)
def hi(a,b=1):
    return lo(a,b)+F(2,D)
def up_sqrt(a):
    a=F(a)
    return F(isqrt(a.numerator * D**2 // a.denominator)+1,D)
def dec(x,upper=False):
    # outward decimal rounding, for reporting positive bounds only
    assert x>0
    t=(x*10**6).__floor__()+int(upper)
    return str(t//10**6)+'.'+str(t%10**6).zfill(6)

T=F(9,5)
q=1/T
ell=1-q
def spectral():
    # The fixed spectral weight is b*c for both thresholds.
    b=F(5,7)
    for m,beta in [(8,F(710,1000)),(16,F(729,1000))]:
        r=F(1,m)
        assert 1 < (1-r)/b < (1+r)/b < T
        z=(1-r*r)/(T*b**2)
        assert z>1
        val=(2*b-2/T+b*lo(z.numerator,z.denominator)-b*hi(4,3)/4)/ell
        assert val>beta
        print('Lower bound for m =',m,':',dec(val))
    assert (F(710,1000)+2*F(729,1000)-2)/8 == F(21,1000)
    assert b*2*lo(3)>2*ell
    assert hi(4,3)/2 - 2*lo(9,5) < -F(7,10)
    assert lo(12)/2 > F(7,10)
    # Euler's constant > H_1000 - log(1001); pi > 3.14.
    gamma=sum(F(1,i) for i in range(1,1001))-hi(1001)
    assert gamma>F(576,1000)
    ent=q*hi(9,5)+ell*hi(9,4)
    refl=2*hi(2)-2*(1+q)*lo(14,9)+2*q*hi(10,9)
    const=-gamma-lo(628,100)+(ent+refl/2)/ell
    assert const<-F(72,100)
    assert hi(2)+hi(3)/4 < F(97,100)
    assert hi(10)/2 + hi(4,3)/8 < F(1188,1000)
    # Each fourth root branch above 1 yields labels 1, infinity, 0, 0.
    for m in range(1,9):
        Dm=lambda k: 1-F(gcd(k,4),4)
        c=F(2,3)*Dm(m)+(1+Dm(2*m)+2*Dm(m))/12
        assert c==(F(3,4) if m%2 else (F(1,2) if m%4 else F(1,12)))
        # At 4|m and e=1 the actual error vanishes by the large orders.
        e2=F(1,2)+c/2
        if m%2==0: assert e2<=F(3,4)
    assert F(2,5)/2 + F(3,5)*F(1,2)*F(3,4) == F(17,40)
    assert F(2,3)*3+F(1,3)*F(25,4)==F(49,12)
    print('K_+(9/5) < -'+dec(-const)+'. Local constants and branch costs passed.')

def branch_audit():
    """Enumerate the cases in the five-square argument, independently of C(k)."""
    from itertools import permutations, product
    # Each label has four equally likely images. The last component
    # of a state is the absolute ramification index.
    def step(lab,w,e):
        if lab=='ordinary':
            return [('ordinary',0,e)]*4
        if lab=='one':
            return [('one',2*w,e),('pole',2*w,e),('zero',w,e),('zero',w,e)]
        k=F(w)*e
        assert k.denominator==1
        return [('ordinary',0,e*4//gcd(4,k.numerator))]*4
    @lru_cache(None)
    def run(lab,w,e):
        cost=gain=pole=0
        outcomes=[end for mid in step(lab,w,e) for end in step(*mid)]
        for a,u,f in outcomes:
            if a=='ordinary':
                cost+=1-F(1,f)
            else:
                m,beta=(8,710) if a=='zero' else (16,729)
                cost+=int(u<m)
                gain+=F(beta,1000)*u
                if a=='pole': pole+=u
        return tuple(F(x,16) for x in [cost,gain,pole])
    names=['zero','pole','one']
    for e in [1,2]:
        for k in range(1,33):
            w=F(k,e)
            c,g,h=[sum(a)/3 for a in zip(*(run(l,w,e) for l in names))]
            assert h==w/12 and g-2*h==F(14,1000)*w
            if e==1 and k%4==0: assert c==0
            if e==1 or k%2==0: assert c<=F(3,4)
    # Four nonpivot residues. For one collision take the colliding
    # pair to be {0,1} and consider both possibilities for its signs.
    for u in [0,1,2,3,4,5,10,100]:
        for l in [0,1]:
            cost=width=0
            for s in product([-1,1],repeat=4):
                def delta(i,j):
                    return 0 if s[i]!=s[j] else 2*u+l*int({i,j}=={0,1})
                for a,b,c,d in permutations(range(4)):
                    vals=[delta(a,b)+delta(c,d),delta(a,c)+delta(b,d),delta(a,d)+delta(b,c)]
                    w=max(vals)-min(vals)
                    assert vals.count(min(vals))>=2
                    lab='ordinary' if w==0 else names[vals.index(max(vals))]
                    width+=w
                    cost+=run(lab,w,1)[0]
            assert F(width,16*24)>=F(3,2)*u
            assert cost/(16*24)<=l*F(3,8)
    print('Branch tree, pole balance, sign patterns and one-collision charges passed.')

ps=[p for p in range(2,2401) if all(p%d for d in range(2,isqrt(p)+1))]
def t(k):
    return ((3*k*k-2*k) if k%2==0 else (3*k*k-4*k+1))//8

def finite():
    assert 2*4000+6*(156).bit_length()+4==8052
    assert (1800).bit_length()==11
    assert t(12)==51 and t(13)>52
    assert max(t(k) for k in range(13,22))==155
    assert [t(k) for k in range(1,6)]==[0,1,2,5,7]
    assert all(t(k)==((3*(k-1)+(1 if k%2 else 2))**2-1)//24 for k in range(1,221))
    assert prod(ps[:18])>10**23
    for k in range(22,220): assert t(k)<90*(k-20)
    assert 21*4000//20+6*11+8 == 4274
    assert 4000*lo(2)>2565
    assert t(220)>=90*(220-20)
    assert 13*F(7,8)+F(3,2)<13
    print('Inclusive prefix inequalities and the 4000-bit step height cap passed.')

def weighted_sums():
    y=2400
    jumps=[]; first=0
    for p in ps:
        v=p
        worst=0
        while v<=y:
            worst=max(worst,hi(v)*hi(y,v))
            jumps.append((v,p))
            v*=p
        first+=worst
    prev=1; psi=0; second=0
    for v,p in sorted(jumps):
        second+=up_sqrt(psi)*hi(v,prev)
        prev=v
        psi+=hi(p)
    second+=up_sqrt(psi)*hi(y,prev)
    assert first<2303 and second<94
    print('Prime integrals bounded above by',dec(first,True),'and',dec(second,True))

def determinant():
    # Primes >= 5 lie in two residue classes modulo 6. Check the
    # base of the primorial induction, then p_{s+1} >= 3s-2 > e(s+1).
    assert prod(ps[:20]) >= 20**20 and 3*20-2 > F(272,100)*21
    k=220
    assert (k-4)*lo(k-4)>5*k and lo(2)<1 and hi(2)<1<lo(4)
    assert 2565 + 2*(1000-220) < 5*1000 + 1
    assert F(2565-1,k)<F(117,10)

    # Write F_K(x)=a-b/x-(c*sqrt(x)+d)/x^2. We take a lower
    # enclosure of a and upper enclosures of b,c,d at the one endpoint.
    A = lo(2400)
    D = hi(3*k*k,4)
    Y = hi(3*k*k,8)
    # In 220 <= K <= 1000, 2(1-11/K)A-log(K)/9 increases,
    # and (log Y)/K, D/K and D^2/K decrease.
    assert 22*A*9>1000 and lo(3*k*k,8)>2 and lo(3*k*k,4)>10 and F(1,k-1)+F(4,10)<1
    r = F(k-1,k)
    a = r*(2*F(k-11,k)*A+F(2*(k-10),9*k)*lo(2)-hi(k)/9-10*Y/k)-F(1,k)
    b = r*2*2303/k
    c = r*2*94*D/k
    d = r*2*hi(2400)*D**2/k
    assert a>F(69,5) and b<21 and c<9 and d<8
    for x in (F(5),F(117,10)):
        # The coarser coefficients are the inputs to the Lean comparison.
        lower = F(69,5)-21/x-(9*(x+9)/6+8)/x**2
        assert lower > x
    print('Normalized determinant inequality verified at both endpoints.')

def final_check():
    assert 2*lo(38416)-hi(189)>F(158,10)
    a=F(21,1000); b=F(17,40)
    c=b+a/5-F(1,20)
    d=F(97,200)+3*F(1188,1000)-F(7,10)+(F(49,12)-5*(b-F(1,20)))*hi(2)
    assert c==F(3792,10000)
    assert d<F(489,100)
    def twice_over_a(k):
        logL=hi(3*k*k,2*(k-5))
        return 2*(c*(10*logL-F(79,10))+logL/2+hi(3*k*k,8)/(k-5)+F(489,100))/a
    worst=max(twice_over_a(k) for k in range(13,221))
    print('For 13 <= K <= 220, upper bound on log q:',dec(worst,True))
    assert worst<F(2564601,1000)
    assert 2*(10*c+F(1,2))/a < 2*220
    assert lo(3*220*220,8)>2
    print('All scalar checks passed.')
if __name__=='__main__':
    spectral(); branch_audit(); finite(); weighted_sums(); determinant(); final_check()
