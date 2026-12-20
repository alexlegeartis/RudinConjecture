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
    assert hi(4,3)/2-2*ell/b < -F(7,10)
    assert b*2*lo(3)>2*ell
    assert lo(12)/2 > F(7,10)
    # Euler's constant > H_1000 - log(1001); pi > 3.14.
    gamma=sum(F(1,i) for i in range(1,1001))-hi(1001)
    assert gamma>F(576,1000)
    ent=q*hi(9,5)+ell*hi(9,4)
    refl=2*hi(2)-2*(1+q)*lo(14,9)+2*q*hi(10,9)
    const=-gamma-lo(628,100)+(ent+refl/2)/ell
    assert const<-F(72,100)
    assert hi(4)/2 + hi(3)/4 < F(976,1000)
    assert hi(10)/2 + hi(4,3)/8 < F(119,100)
    # Above 1 the four costs for integral width are bounded by these four terms.
    assert (1+F(1,2)+2*F(3,4))/4 == F(3,4)
    # Keep the four distances to the fixed pivot separate.
    assert F(1,2)-F(3,8)==F(1,8)
    # Every integral chart has the same Jacobian up to sign.
    # Compare coefficients by evaluating the quadratic at three points.
    for t in (-2,0,2):
        X,Y=2*(t*t+1),(t+1)**2
        dX,dY=4*t,2*(t+1)
        for a,b,da,db,sgn in [(X,Y,dX,dY,1),(Y-X,Y,dY-dX,dY,-1),(Y,X,dY,dX,-1)]:
            assert b*da-a*db == sgn*4*(t*t-1)
    assert 2-F(25,4)==-F(17,4)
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
        cost=gain=height=0
        outcomes=[end for mid in step(lab,w,e) for end in step(*mid)]
        for a,u,f in outcomes:
            if a=='ordinary':
                cost+=1-F(1,f)
            else:
                m,beta=(8,710) if a=='zero' else (16,729)
                cost+=int(u<m)
                gain+=F(beta,1000)*u
                height+=F(u,3)
        return tuple(F(x,16) for x in [cost,gain,height])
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
    print('Branch tree, symmetric height, minor valuations and sign averages passed.')

ps=[p for p in range(2,2501) if all(p%d for d in range(2,isqrt(p)+1))]
def t(k):
    return ((3*k*k-2*k) if k%2==0 else (3*k*k-4*k+1))//8

def finite():
    # The same height bound for every quartet in each search.
    for r,L,h in [(9,96,4600),(21,2020,4274)]:
        assert (r-1)*(1+4*L.bit_length()) + 4000*r <= h*(r-1)
    assert 4*(96).bit_length() + 3600*5//4 <= 4600
    assert t(12)==51 and t(13)>52
    # Each entry is the exact maximum over odd steps and square starts.
    squares = {i*i%64 for i in range(64)}
    caps = [max(sum((a+q*i)%64 in squares for i in range(t(k)+1))
                for q in range(1,64,2) for a in squares) for k in range(5,13)]
    assert caps == [3,4,4,6,7,9,10,11]
    for k in range(5,13):
        assert t(k)//2<=t(k-1)
        assert 8*t(k)==3*k*k-2*k-((2*k-1) if k%2 else 0)
    for k in range(9,13):
        assert all(t(k)-t(k-i) <= 12*i for i in range(1,k-4))
    print('The eight record thresholds and the odd-step residue bounds passed.')
    assert [t(k) for k in range(1,6)]==[0,1,2,5,7]
    assert all(t(k)==((3*(k-1)+(1 if k%2 else 2))**2-1)//24 for k in range(1,251))
    assert t(248) == (3*248**2-2*248)//8 == 23002
    for k in range(13,249): assert 8*t(k)<=3*k*k-2*k<=8*t(248)
    # The number of missed positions before hit j is n[j]-j.
    # Both bounds are convex quadratics. Also check every integer endpoint.
    for first,last,r,stride in [(13,21,9,12),(22,248,21,101)]:
        for k in range(first,last+1):
            assert 3*k*k-2*k < 8*((k-1)+(stride-1)*(k-r+1))
    assert t(20)==145 and t(20)-19 < 11*(20-8)
    assert 21*4000//20+6*11+8 == 4274
    assert 3*4000*lo(2)>32*249
    assert 13*F(7,8)+F(3,2)<13
    print('Inclusive prefix inequalities and the 4000-bit step height cap passed.')

def determinant():
    # The rank estimate and the base case for the determinant.
    k=249
    # s >= K/8 implies s >= 32. Induct using p_(s+1) >= 3s-2.
    assert k > 8*31 and prod(ps[:32]) > 32**32
    assert 3*32-2 > F(11,4)*33 and lo(11,4) > 1
    # Three applications of the trace estimate, including the integer roundings.
    for a,b,n in [(8,F(16,5),85),(2,F(12,5),12),(F(10,9),2,5)]:
        assert F(33,32)*a*b**2 < n
    assert 2*(k-85)>k and 10*(k-12)>9*k and 3*100<4*81
    assert 10*(1+hi(k)) < k*lo(4,3)
    assert len(ps[1:k-10])==k-11
    assert ps[k-11]==1499 and ps[k-10]>1500
    assert prod(ps[1:k-10]) > 2**2108
    lower=(6*2108+k-12)*lo(2)
    upper=(F(k,2)+42)*8*hi(2)+32*k+33
    assert lower>upper
    # p_(K-9) >= 2K from K=249 on, by gaps of at least two.
    assert ps[k-10] >= 2*k and F(11,2)*lo(k)+7*lo(2)>33
    assert 32*k**2 <= (32*k+33)*(k-1)
    assert F(k+1,2*k)+F(42,k)<1
    print('At K=249, the determinant requires log |Delta| >',dec(lower),
          'and log |Delta| <',dec(upper,True))

def final_check():
    # Jensen, one bound for each of the ten distances over the windows.
    assert prod(F(4,j)**(5-j) for j in range(1,5))==F(2**15,9)
    assert lo(2**15,9)>F(819,100)
    assert prod(F(4,j) for j in range(1,5))==F(32,3)
    assert lo(32,3)>F(2367,1000)
    a=F(21,1000)
    c=F(3,8)-F(1,12)
    d=F(1,8)+a/2+F(1,12)
    z=F(976,2000)+3*F(119,100)-F(7,10)+F(17,4)*hi(2)
    assert c==F(7,24) and d==F(5,24)+a/2 and z<F(6304,1000)
    w=10*c+4*d+F(1,2)
    assert w==F(4292,1000)
    u=F(6304,1000)-c*(F(819,100)+5*lo(2))-d*F(2367,1000)
    assert u<F(2388,1000)
    # One window of span at most 51 can take U=256.
    assert 4*51<=256
    assert w*hi(256)+F(2388,1000)<a*3600*lo(2)/2
    # Convex on [5,249]. Thereafter U/K is decreasing.
    assert all(3*k*k <= 380*2*(k-4) for k in (5,249))
    assert w*hi(380)+F(2388,1000)<F(27888,1000) and w<F(27888,1000)
    assert a/2*F(32,3)==F(27888,249000)
    print('The spectral estimate implies 3 log q < 32 max(K,249).')
    print('All scalar checks passed.')
if __name__=='__main__':
    spectral(); branch_audit(); finite(); determinant(); final_check()
