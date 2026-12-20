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
    # Above 1 the four costs for integral width are bounded by these four terms.
    assert (1+F(1,2)+2*F(3,4))/4 == F(3,4)
    # The pivot accounts for 2/5 of all pair valuations.
    assert F(2,5)/2 + F(3,5)*F(3,8) == F(17,40)
    assert F(2,3)*3+F(1,3)*F(25,4)==F(49,12)
    print('K_+(9/5) < -'+dec(-const)+'. Local constants and branch costs passed.')

def branch_audit():
    """Enumerate the cases in the five-square argument, including ramified widths."""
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
    # Check the minor expansion on every sign pattern for samples of
    # integral orders and unit collisions, including the case R = 1.
    from itertools import combinations
    pairs=list(combinations(range(4),2))
    for u,R in [(0,1)]+[(u,0) for u in [0,1,2,3,4,5,10,100]]:
        for residues in [(0,1,2,3),(0,1,6,3),(0,1,6,11),(0,1,6,26),(0,1,26,31)]:
            def order(i,j):
                t=abs(residues[i]-residues[j])
                a=0
                while t%5==0:
                    a+=1
                    t//=5
                return a
            extra=sum(order(i,j) for i,j in pairs)
            cost=width=errors=0
            for s in product([-1,1],repeat=4):
                def minor(i,j):
                    return (2*u+order(i,j)) if s[i]==s[j] else 0
                err=sum(order(i,j) for i,j in pairs if s[i]==s[j])
                errors+=err
                for a,b,c,d in permutations(range(4)):
                    vals=[minor(a,b)+minor(c,d),minor(a,c)+minor(b,d),minor(a,d)+minor(b,c)]
                    w=max(vals)-min(vals)
                    assert vals.count(min(vals))>=2
                    if err==0: assert w in [0,4*u]
                    lab='ordinary' if w==0 else names[vals.index(max(vals))]
                    width+=w
                    cost+=run(lab,w,1+R)[0]
            assert F(errors,16)==F(extra,2)
            assert F(width,16*24)>=F(3,2)*u
            assert cost/(16*24)<=F(R,2)+F(3,8)*extra
    print('Branch tree, pole balance, minor valuations and sign averages passed.')

ps=[p for p in range(2,2501) if all(p%d for d in range(2,isqrt(p)+1))]
def t(k):
    return ((3*k*k-2*k) if k%2==0 else (3*k*k-4*k+1))//8

def finite():
    # The same height bound for every quartet in each search.
    for r,L,h in [(13,156,8052),(21,1800,4274)]:
        assert (r-1)*(1+4*L.bit_length()) + 4000*r <= h*(r-1)
    assert t(12)==51 and t(13)>52
    assert max(t(k) for k in range(13,22))==155
    assert [t(k) for k in range(1,6)]==[0,1,2,5,7]
    assert all(t(k)==((3*(k-1)+(1 if k%2 else 2))**2-1)//24 for k in range(1,221))
    assert prod(ps[:18])>10**23
    for k in range(22,220): assert t(k)<90*(k-20)
    assert 21*4000//20+6*11+8 == 4274
    assert 4000*lo(2)>2590
    assert t(220)>=90*(220-20)
    assert 13*F(7,8)+F(3,2)<13
    print('Inclusive prefix inequalities and the 4000-bit step height cap passed.')

def determinant():
    # The normalized Gram matrix has nullity at most three.
    # log Q >= (K-4) log(K-4) > K (log K - 1/8) > K log(2Y)/2.
    k=220
    assert prod(ps[:20]) >= 20**20 and 3*20-2 > F(272,100)*21
    assert 4*(1+hi(k)) < F(k,8) and lo(4,3)>F(1,4)
    assert lo(k)-F(1,8)>5 and lo(4)>1

    # Two finite sums for the single trace estimate. Only odd primes occur.
    y=2500
    first=second=0
    for p in ps[1:]:
        v=p
        worst=0
        while v<=y:
            worst=max(worst,hi(v)*hi(y,v))
            v*=p
        first+=worst
        second+=hi(y,p)**2
    assert first<2390 and second+3*hi(y)**2 < 35**2
    print('Trace and squared Frobenius bounds:',dec(first,True),dec(second+3*hi(y)**2,True))

    # Compare the two coefficients on the full, finite range.
    bounds=[]
    for n in range(220,720):
        r=F(n-1,n)
        a=r*(2*F(n-8,n)*lo(y)+F(n-7,3*n)*lo(2)-hi(n)/6-7*hi(3*n*n,8)/n)-F(1,n)
        b=2*r*(2390+35*hi(3*n*n,4))/n
        assert a>14 and b<25
        bounds.append((a,b))
    print('For 220 <= K < 720, a >',dec(min(a for a,b in bounds)),
          'and b <',dec(max(b for a,b in bounds),True))
    assert 2150+2*720 < 5*720+1 and F(2150+2*k-1,k)<F(59,5)
    assert max((5-7)**2,(F(59,5)-7)**2)<24
    print('Squared distance from 7 is less than 24.')

def final_check():
    # Jensen, one bound for each of the ten distances over the windows.
    assert prod(F(4,j)**(5-j) for j in range(1,5))==F(2**15,9)
    assert lo(2**15,9)>8
    a=F(21,1000); b=F(17,40)
    c=b+a/5-F(1,20)
    d=F(97,200)+3*F(1188,1000)-F(7,10)+(F(49,12)-5*(b-F(1,20)))*hi(2)
    assert c==F(3792,10000)
    assert d<F(489,100)
    # For K <= 60 use U <= 100, Y <= 1350, K-5 >= 8.
    # For K >= 60 majorize log U and log Y by tangents.
    w,z=F(43,10),F(186,100)
    assert 10*c+F(1,2)<=w and F(489,100)-8*c<=z
    assert hi(1350)<F(73,10) and hi(310)<F(5738,1000)
    assert w*hi(100)+hi(1350)/8+z < a/2*(2150+2*13)
    assert F(73,10)<F(14,100)*55 and F(1,30)<F(14,100)
    assert w*(hi(310)-1+F(9,310))+F(14,100)+z < a/2*2150
    assert w*F(3,620)<a
    print('The spectral estimate implies log q < 2150 + 2K.')
    print('All scalar checks passed.')
if __name__=='__main__':
    spectral(); branch_audit(); finite(); determinant(); final_check()
