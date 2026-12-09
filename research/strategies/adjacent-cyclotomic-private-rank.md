# Adjacent cyclotomic factors recover private primes for repeated largest primes

Refs #1 (target, exploration), #63/#89/#141 (independent second-band
square seeds). Primary role: mathematical research. No target, graph
or active route changes.

## Statement and delta

For odd s>1 set C_s=(2^(s²)+1)/3. Call a prime private at s if it
has odd valuation in C_s and does not divide any C_u with positive
odd u<s. In #141's exceptional case write s=t p^a with p the largest
prime, p not dividing t, p=1 mod 8 and ord_p(2)=2t².
This note proves a private prime whenever a>=2. The prime may
come from the adjacent non-square cyclotomic index
2t²p^(2a−1), rather than the highest index 2s².

Remaining potential exceptions have a=1. Their number for s<=Y
is O(Y^(3/5)/log Y) by Brun–Titchmarsh; consequently the rank
of the C_s classes is at least Y/2−O(Y^(3/5)/log Y).
This does not select a prime in an admissible band for each
prescribed square degree n.

## Pair cancellation and privacy

Write f=2t², U=rad(t), r=pU, and b=t² p^(2a−2)/U.
By the cyclotomic substitution identity, for X=2^b the adjacent
factors are Phi_(fp^(2a−1))(2)=Phi_(2r)(X) and
Phi_(fp^(2a))(2)=Phi_(2r)(X^p).
The only possible nonprimitive prime divisor of either is p:
any other nonprimitive divisor q must divide t and would require
ord_q(2) to be a multiple of p^(2a−1), impossible since q<p.
This uses the LTE support criterion of #141, which also makes
the p-valuation exactly 1 in each factor. So their product has
the nonprimitive factor p². The product is nonsquare by the gap
below; therefore at least one primitive prime has odd valuation.

Such a prime has order 2t²p^(2a−1) or 2s² and exceeds p.
It cannot be a nonprimitive divisor of any other cyclotomic
factor in C_s because no prime >p divides s. To divide
2^(u²)+1 it would require t²p^(2a−1)|u², so t p^a | u.
It is therefore private at s. The argument does not require
the highest cyclotomic factor divided by p to be nonsquare.

## Gap for the product, rather than either quotient

Assume U>=3 (t=1 is excluded by p=1 mod8 and ord_p(2)=2).
Let q be the least prime of U, tau=2^omega(r),
P(Z)=Phi_(2r)(Z), Q(Z)=P(Z)P(Z^p), and d=deg(Q)/2
=(p²−1)phi(U)/2. Q is monic reciprocal, constant 1, with odd
linear coefficient. The expansion sqrt(Q(Z)) at zero has exact
dyadic coefficient valuation −i−v_2(i!) in degree i>=1:
expand in powers of Q−1, and the term of index i has uniquely
least valuation because the linear coefficient is odd. Therefore
S(X)=sum_(i=0)^d [Z^i]sqrt(Q(Z)) X^(d−i) has reduced
denominator 2^B with B=d+v_2(d!)<=2d−1 for even X.

On rho=1−1/(2q), the cyclotomic product formula bounds
|sqrt(P(Z))| by 2^(q/2+tau−1) for |Z|<=rho, just as in #141:
the factor of index 1 costs sqrt(2q), and each remaining factor
costs at most 2 because its index is >=q. The same bound applies
to Z^p, hence the product bound is 2^(q+2tau−2).
Cauchy's estimate for the tail at 1/X gives a strict error
bound <2^(q+2tau−1+(d+1)/q−b) for sqrt(Q(X))−S(X) in absolute
value, since rho^q>1/2 and rho X>2. It remains to pay the exact
denominator. Since b>=p² U and phi(U)<=U(1−1/q),
\[
 b-2d\ \ge\ p²U/q,\qquad (d+1)/q\le p²U/(2q).
\]
Also q+2tau<=U+8U/q<=11U/3 (use
2^omega(U)<=2U/q) while p²/(2q)>=25/6 as p>=q+2.
Thus the above error times 2^B is strictly less than 1.
It is smaller than the distance of S(X) from the integers,
so the square root is not integral.

## Remaining exceptional count

Only s=t p with p prime, p congruent to 1 modulo 2t² and dividing
2^(t²)+1, need be counted. For t<=T=Y^(1/5), the product of the
distinct primes gives O(t²/log(2t)) candidates per t. Summing gives
O(T³/log T). For T<t<=Y^(1/4), use the [Montgomery–Vaughan
Brun–Titchmarsh bound](https://www.math.columbia.edu/~goldfeld/Brun-Titchmarsh.pdf)
at x=Y/t, modulus 2t², bound O(Y·(t/phi(t))/(t³ log Y)).
Here log(x/(2t²)) is bounded below by a positive multiple
of log Y. The sum over t>T of (t/phi(t))/t³ is O(T^-2):
sum_(t<=Z) t/phi(t)=O(Z) by the divisor expansion
t/phi(t)=sum_(d|t)mu²(d)/phi(d) and a convergent Euler product
for sum 1/(d phi(d)), then use dyadic summation.
For t>Y^(1/4), counting all progression elements gives
O(Y sum t^-3)=O(Y^1/2). This proves the stated bound.
Triangular squareclass independence follows by taking the
largest seed in any proposed nonempty dependency.

## Replay

Run: node Yamamura/Research/adjacent_cyclotomic_private_rank.js.
Hosted V8 BigInt: 18 exact adjacent-product nonsquareness controls
for nine radicals with two admissible b each, up to 3,660,480 bits;
integer verification of the gap inequality and the existence
certificate for the actual exceptional repeated seed
s=9*135433²=165078877401. Here p=135433 has order 162 for base 2;
for this huge seed the script checks the small integer inequality
and order only, not the full adjacent product or a named primitive
prime. The existence proof above supplies a private prime.

Standalone Node, Lean, cache, standard tests, verifier NOT RUN.
First formal goal: odd-linear-coefficient dyadic denominator, then
the reciprocal square-root bound and the two-level LTE support
argument. Next: lake exe cache get; python3 -m unittest discover -s tests;
python3 scripts/verify.py.
