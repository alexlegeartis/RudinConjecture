from fractions import Fraction as F
from math import factorial
# Lower power series bounds suffice for all comparisons.
def lo_exp(x):return sum(F(x**j,factorial(j)) for j in range(1,25))+1
assert lo_exp(8)>3*60**2//16
assert lo_exp(12)>3*500**2//16
assert F(1,52)+F(8,7218)<F(1,49)
assert F(1,60)+F(12,7218)<F(1,49)
assert F(1,499)+F(12,7220)<F(1,49)
assert F(6440,500)+16<32
assert 3*500**2//16 > 3**4 # derivative: log(3*500²/16)>4 since e<3.
# From atanh(9/11) series for log(10), positive finite lower bound.
L=2*sum(F(9,11)**j/j for j in range(1,81,2))
assert 3135*L>7218
for k in range(3,300):
 assert min(a*(a-1)//2+(k-a)*(k-a-1)//2 for a in range(k+1)) >=F(k*(k-2),4)
print('Exact onset threshold comparisons and weighted pair denominator checked.')
