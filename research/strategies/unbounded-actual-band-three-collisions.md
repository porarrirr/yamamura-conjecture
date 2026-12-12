# Unbounded actual depth-one collision supports in Band 3

Scope #1 comment 7649600175; relates to #693, #698, #739, #758–#760.
This is a limitation of counting actual collision sites, not a
refutation of Yamamura or a claim that all those sites are locally
square. The constant term is always one.

## The uniform statement

For every k≥1 and any finite forbidden prime list, there are k
distinct odd primes p_i outside the list and a further prime
ell outside it, together with a positive-lower-density set of
square roots in a fixed CRT progression, such
that every corresponding odd-square degree in this set is strict
Q3 and has the following properties.

1. At every p_i there are precisely two distinct split critical
   contacts in the entire actual mod-p_i critical grid. They have
   depth one in the LCM-cleared critical product, whose valuation
   is exactly two. The unscaled rational discriminant has the
   even valuation 2−a_i(n−1), where p_i^a_i is the maximal
   p_i-power at most n. The two local Hasse signs are opposite, with
   (−,+) exactly when the local determinant is square.
2. At ell the full normalized discriminant unit is nonsquare,
   independently of all the p_i. There is no claim of odd valuation
   at ell.
3. Consequently there is no absolute upper bound on the number
   of actual collision places, even restricting to two split
   depth-one contacts with the indicated Hasse ratio. Quantitatively
   on an infinite sequence the count is at least a constant times
   log log n / log log log n.

The finite seed below specifies **five** such places where the
unit is in fact square and the product of the two signs over the
five is (−,+), and gives a separate ell witness. Neither the
uniform statement nor the finite seed claims that all other
collision places have these properties.

## Selecting the primes

The normalized Band-3 polynomial is
H_3(X)=X(2X²+3X+6)/6. Let alpha,beta be the two roots of the
quadratic, K=Q(sqrt(−39)), and L the splitting field of
2T⁴+3T²+6. The squareclasses defining L/K are alpha,beta,
whose product is 3. The rational norm of each is 3, so
neither is a square and the two are independent over K.
Neither −1 nor 22 nor −22 is in their span in K×/K×²:
the classes with an alpha or beta coefficient are ruled out
by the nonsquare rational norm, and the rational candidates
d or d/3 for d=−1,22,−22 are neither rational squares nor
in the rational squareclass −39. Hence L is disjoint from
Q(i,sqrt(22)). [Fixed-field Chebotarev](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf)
gives positive natural prime density for splitting completely
in L while both the −1 and 22 characters are negative.
At such an unramified p>13 the two roots x,y are distinct,
nonidentity, and squares in F_p. Since p≡3 mod 4, both have
odd order. Also (1−x)(1−y)=11/2 has character −1.

Take a large dyadic reference x0=(13/8)·2^u. Select k such primes
in (x0/3.6,x0/3.4), and ell≡7 mod 24 in (x0/2.8,x0/2.3);
the latter exists by the fixed progression prime number theorem.
At ell the order of 2 is odd, chi(2)=+1 and chi(3)=−1.
Take D to be the lcm of all the selected root orders and the
order of 2 at ell. The primes all lie within a factor of two,
so none divides another's p−1, or D. Thus the CRT root class
s≡0 mod D, s≡1 mod each p_i and ell, s odd exists. It makes
n=s² divisible by every indicated order and coprime to all
the marked primes.

## A common second digit with all exact depths one

Select an integer m in [0.99 x0,1.01 x0]. For each p_i
this interval is inside (3p_i,4p_i), and the real reference
m+1/2 is in strict Q3 and Band 2 at ell. For a split root y let
t be its Teichmüller lift. At later sizes n with maximal
p-power p^a, a≥2, and floor(n/p^(a−1))=m, the exact
normalized value modulo p² at t comes from the terms
indexed p^(a−1)j, j≤m. The coefficient is p/j if p∤j,
and 1/(j/p) otherwise. The constant term vanishes and
t^(p^(a−1))=t. Modulo p the value is H_3(y)=0.
Write D_y(m) for the divided digit modulo p.

For m and m+g in the interval, D_y(m+g)−D_y(m) is
y^m times Σ_(j=1)^g y^j/(m+j). Its common numerator as a
polynomial in m is nonzero of degree at most g−1: at
m=−j only the j-th term survives, with nonzero value,
since 1≤g<p. Thus for each g there are at most g−1 starts
of pairs of zeros of D_y at separation g. Among consecutive
zeros count gaps ≤H by Σ_(g≤H)(g−1), and count the others
by p/H. H≈p^(1/3) gives O(p^(2/3)) zero digits per root,
uniformly in the root and p. Therefore all 2k digits
are simultaneously nonzero at some common m in the
interval once x0>C k³, with sufficiently large absolute C.
The count of available primes at this size is more than k
for all sufficiently large k; smaller k can use larger x0.
This step does not assume anything about the distribution
of quadratic signs of the nonzero digits.

## Actual local forms and infinitely many actual degrees

The open log windows for the first two digits at each p_i,
the first digit at ell, and strict Q3 all hold at m+1/2.
Take the real sequence (m+1/2)·2^t and simultaneously
return its prime log clocks close enough to the reference.
Compact torus recurrence gives bounded gaps between returns
to a smaller open box, without independence of reciprocal
logarithms. Around each sufficiently late return is a fixed
positive-width log interval of integer square roots, in which
a positive proportion of the CRT progression occurs.
Since good windows have bounded spacing on the log axis,
this gives positive lower relative density below each large
square-root cutoff. All auxiliary p exponents are now ≥2.

At each p_i the two roots x,y are the only nonzero contacts
in H_3 and both are critical by their odd orders. Since p_i∤n,
the critical divisor is separable, and the nonzero divided
digits give exact depth one at both. Let sng be the product
of the two divided digits. The regular part has character
chi_p(−(1−x)(1−y)): up to squares,
it is the product of stationary monomials on the regular
roots times G_0(x)G_0(y), where G_0=G_n/((X−x)(X−y)).
Use G_n'(x)=n/(x(x−1)) and
(x−y)(y−x)=−(x−y)². The degree of the regular factor is
even, the common 1/3 scalar is a square factor, and xy=3
occurs to even total power. Since chi_p(−1)=chi_p(11/2)=−1,
the regular unit is a square. The full angular character
is chi_p(sng). The two local trace signs are
(chi_p(−sng),chi_p(−sng)chi_p(11/2)), giving the claim.
At ell the Band-2 unit class is (2^n+1)/3; since the CRT makes
2^n=1 modulo ell its character is −1.

For the quantitative conclusion choose x0=Theta(k³) for large k.
The fixed CRT modulus L0 is at most (2x0)^{O(k)}, and the log
width sufficient for the reference digits is c/x0. Put
T0=ceil(2 log_2(C L0 x0)) for a sufficiently large constant C.
Use Dirichlet pigeonholing on the k+1 clocks with step
T0(log_{p_i}2, log_ell 2) and box side 1/Q, Q=O(x0 log x0)
chosen large enough. Some integer 1≤j≤Q^{k+1} gives a good
return t=jT0 (the p-clock error times log p is O(1/x0)).
The root interval has length greater than L0 by the lower
bound on t, and the resulting n satisfies
log log n = O(k log k). The degrees tend to infinity as the
selected primes increase. Rearranging gives the claimed
lower bound on the actual collision count on a subsequence.
No short prime intervals or GRH are used.

## Keep the nonsplit square site at 59 while adding arbitrarily many pairs

The same unbounded count can be imposed **on the actual nonsplit
family of #759**, preserving full local squareness and Hasse
(−,+) at 59 and the separate nonsquare witness at 47. Let
M_0=227985784010710 be its square-root modulus. In the Chebotarev
selection for the new Band-3 primes, additionally prescribe
p≡58427 mod M_0. This is compatible: the explicit prime 58427 from
the table below already has both odd-order roots splitting in
the required field and the prescribed (−1,22) characters. It is
unramified in the compositum with Q(ζ_(M_0)): it is coprime to
M_0, and the quartic 2T⁴+3T²+6 has four simple roots modulo it.
Thus its actual Frobenius class in the compositum gives precisely
these simultaneous requirements, and occurs with positive density.
The compatibility check gcd((58427−1)/2,M_0)=1 ensures the
new odd root-order modulus D is coprime to M_0.

Instead of the dyadic reference x0 used above, take x0 at a late
interior reference window of #759, with a fixed positive relative
margin at 2, 59 and 47. Such windows have bounded log gaps by the
same compact recurrence. Choose the new primes proportionally
close to x0/3.5, and choose the common second digit m in a fixed
smaller proportional interval about x0. The O(k x0^(2/3))
bad-index bound holds in that interval as before. Since D is
coprime to M_0 and the new large primes, impose s congruent to
the #759 root modulo M_0, s≡0 modulo D, and s≡1 modulo each new
prime. Then revisit the joint log windows, including the parity
clock at 59 and first band at 47. This produces a positive lower
relative density within the new CRT class. It keeps the genuine
nonsplit square match at 59 and at least k split depth-one
pairs at other actual collision primes. The newly added pairs
need not be locally square; if one is not, it is an additional
outside obstruction. The separate 47 obstruction is always
present. Bounded relative spacing of the reference windows lets
the same quantitative lower bound be obtained here, with different
fixed constants and two more clocks.

## Five square sites in the same actual CRT family

Take the common reference m=212992 and ell=76159, with the
following five exact finite seeds.

| p | roots | divided digits | angular class |
|---:|:---|:---|:---|
| 58427 | 17459,11753 | 26008,35804 | square |
| 59183 | 50685,38088 | 58585,28664 | square |
| 60383 | 30017,173 | 55349,26870 | square |
| 61007 | 20626,9876 | 48206,43227 | square |
| 62171 | 48374,44881 | 17550,37921 | square |

The exact checker supplies and verifies the CRT progression
using the orders of the roots and of 2 at ell. In particular
the complete single-prime data, the paired signs and the
separate ell witness hold at infinitely many actual strict-Q3
odd squares with the five marked primes on one and the same
degree. The checker also certifies a particular huge actual
member in exact compressed form. With the CRT root class K
modulo M in the script, put

    T = 3596574045186763937892992768355339597327950890675859225,
    X* = (2m+1) 2^(T−1),
    s = least integer congruent to K mod M with s > sqrt(X*),
    n = s².

It never materializes the astronomically large integer.
For each selected prime it bounds T log 2−e_p log p between
±1/(32m) using a finite atanh logarithm series and an exact
rational remainder bound. This proves the digit interval
before CRT rounding. Since M<2^188 and T>1000, CRT rounding
inflates X* by less than 1+1/(16m); all the digit intervals
and the strict-Q3 margin are still strict. Thus the finite
certificate specifies and proves one actual n, not just a
reference size. Lattice reduction was used to find T; the
checker uses only exact integer and rational arithmetic.
The **complete global** collision set need not equal the
five marked sites.

    python3 Yamamura/Research/check_unbounded_band3_collisions.py
    python3 scripts/verify.py

Lean checks the single surviving partial-fraction pole term,
its nonvanishing, the Band-3 marker algebra and the fixture primes.
The finite angular calculations are exact Python. Chebotarev,
root order, the zero-gap bound, and the size recurrence are
written proofs, not a kernel proof of the number-field theorem.
