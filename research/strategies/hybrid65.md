# An elementary two-prime quadratic obstruction for complete mixed support blocks

Exploration for #871 (`odd-composite-witness`), in the setting of #795,
#809, #854, #857 and #869. A conditional test for a **prescribed** degree;
this does not assert that the test always fires. Unlike a character of
the full rational product mod 8, the new sign comes from a quadratic
subfield of **composite** conductor. Neither 5 nor 13 alone has 2 split.

Let n=m², m odd, 65 | m, 3M/2 < n < 7M/4 for the largest dyadic power M≤n.
Write L=lcm(1,…,n) and take exactly the actual A=L F_n. Put
W_d=Res(Φ_d,A)>0 and W=∏_{d|n,d>1} W_d. By the checked conductor product
identity, W has the rational squareclass of the discriminant.
Let t=(5+√65)/2, so t²=5t+10 and O_E=Z[t] for E=Q(√65).
For 65 | d | n set

    B_d = N_{Q(ζ_d)/E} (ζ_d^(−M) A(ζ_d)).

The embedded field is given by the quadratic character modulo 65.
Each B_d is totally positive by pairing inverses (−1 is in the kernel),
and N(B_d)=W_d. Either choice of embedding works if used consistently.

## Whole-block theorem

Take any odd number of **distinct** exact prime supports containing 5 and
13 but not 3. For each such support take *all* divisors d of n with that
support. Optionally include all divisors with each of any number of
further exact supports containing 3, 5 and 13. Denote the resulting
union by J. The theorem also works with J={d} for any squarefree
multiple d of 65 dividing n and prime to 3.

Write

    B=∏_{d∈J} B_d = g(a+bt),    g>0, gcd(a,b)=1,
    R=N(B/g)=a²+5ab−10b²,      X=∏_{e∉J, e|n, e>1} W_e,
    C=gcd(R,X),                 C*=gcd(R,X^k),   k=bit_length(R).

Here X includes *every* omitted conductor. All symbols below are Jacobi,
with denominator 1 giving +1 (also for numerator 0). Then

    (−ab/R) = −(−10/g),        (−(a−4b)b/R) = −(26/g).
    If W is square then, separately for each H=C and H=C*,
       (−10/g)(−ab/H) = (26/g)(−(a−4b)b/H) = −1.            (1)

With H=C any failure produces a prime p of odd valuation in R/C
and W. With H=C* a failure produces a prime p of odd valuation in
R and W, absent from X. In the latter case p≡1 mod 5 and
p mod 13∈{1,3,9}. No factorization or singleton hypothesis enters
(1); C* can be computed by modular powering modulo R. The tests
are not asserted to detect every nonsquare.

For example, when m=3^c 5^a 13^b (a,b positive), take every mixed
conductor containing both 5 and 13 at once; X involves only the 5-free
or the 13-free conductors. More generally, the theorem is simultaneous
for every such J, regardless of the other prime powers of m. It does not
claim that different blocks are marked at different rational primes.

## The dyadic computation

For a primitive d-th root ζ put z=ζ^(M/4), still primitive. After removing
the common odd scalar L/M and ζ^M the actual expansion mod 8 is

    1 + 2(z^(−2)−z²) + 4(z^(−3)+z^(−1)+z).

Indeed only denominators M, M/2, 3M/2, M/4, 3M/4, 5M/4 contribute.
Multiplying by the value at the inverse gives

    1 + 4(z⁴+z^(−4)+z³+z^(−3)) mod 8.

The scalar disappears on each pair. Write χ=(·/5)(·/13),
P_d(k)=∑_{u∈(Z/d)*, χ(u)=1} z^(ku). Therefore
B_d ≡ 1+4(P_d(4)+P_d(3)) mod 8. If d is divisible by 25 or 169,
both sums vanish by grouping the complete lifts under the corresponding
prime. Otherwise d=65h with (h,65)=1. By CRT,

    P_d(k)=c_h(k) P_65(k/h),

where c_h is the Ramanujan sum, division in the period index is modulo
65, and the primitive 65th root is z^h (take ζ_d=ζ_n^(n/d)).
For 3∤h, both c_h(k)=μ(h). Since χ(3)=−1 and χ(4)=1, the two
periods sum to μ(65)=1. Thus B_d≡5 when d is squarefree and ≡1
otherwise. For h=3h₀ or 9h₀ with 3∤h₀, the respective pairs
(c_h(4),c_h(3)) are μ(h₀)(−1,2) and μ(h₀)(0,−3). The two
surviving periods modulo 2 lie in the same half, since 4/(3h₀) and
3/(9h₀) differ by a square. Hence B_{3e} B_{9e}≡1 mod 8 for
3∤e, 65|e; higher powers of 3 give 1. This proves B≡5 mod 8.
The compatibility of the roots is needed only in this paired calculation.

## Two degree-prime checks, uniform in the cofactor

At q=5 or 13 reduce A modulo q, obtaining a unit times the Frobenius
substitution in X H_b(X), with H_b=∑_{i=1}^b X^(i−1)/i,
b=⌊n/q^⌊log_q n⌋⌋<q. A contact at a primitive d-th root reduces to a
root of order d/q^{v_q(d)}. At 5 this would require degree divisible
by ord_13(5)=4, while deg H_b≤3. At 13 the degree is divisible by
ord_5(13)=4 and at most 11, thus 4 or 8. The odd order of the root
must divide v=oddpart(13⁸−1)=25491585 and be divisible by 5; v₅(v)=1.
The included finite Euclidean checks give

    gcd(H_b, (X^v−1)/(X^(v/5)−1))=1 over F_13,    1≤b≤12.

This proves that 5 and 13 are units in every B_d. Moreover B_d mod
the ramified prime over 5 is a **square**: reducing the relative
norm collapses the 5-power roots, and each primitive prime-to-5 root
occurs φ(5^{v₅(d)})/2 times, an even number. This uses surjectivity
of the 5-component character. The product over the remaining roots
belongs to F_5 by Frobenius. The same reasoning works at 13.

## Elementary reciprocal sign and surviving parity

The two real values of t have opposite signs, so a>0 by total
positivity. We have 8|b, ag≡5 mod 8, R≡1 mod 8, (a/5)=(g/5)
and gcd(ab,R)=1, since R≡a² mod b and R≡−10b² mod a,
gcd(a,b)=1, and R is prime to 2 and 5. For b≠0, ordinary
quadratic reciprocity gives, writing b₀ for the odd part of |b|,

    (−ab/R) = (R/a)(R/b₀) = (−10/a)
            = (−2/a)(a/5) = −(−2/g)(g/5) = −(−10/g).

For b=0 one has a=1, R=1 and the same identity follows from ag≡5
mod 8 and (g/5)=1. Similarly take w=t+4=(13+√65)/2, a'=a−4b.
Then R=(a')²+13a'b+26b², gcd(a'b,R)=1 and (a'/13)=(g/13),
because w reduces to zero at 13. The integer a' is odd and may be
negative. For b≠0 one gets

    (−a'b/R) = (R/|a'|)(R/b₀) = (26/|a'|)
             = (2/a)(a'/13) = −(26/g),

since 13≡1 mod 4 and a'≡a mod 8. For b=0 use (g/13)=1.

If W=g²RX is square then R/C and X/C are coprime squares.
Also C* retains exactly the primes of R dividing X, to their full
exponents in R. Hence R/C* is a square too. Conversely if either sign
in (1) fails at H, the corresponding Jacobi character on R/H is
negative. Some p has odd exponent in R/H. At H=C it is absent from
X/C and so has odd exponent in W. At H=C* it is absent from X
and has odd exponent in R and W. No claim on parity in R alone is
made for H=C: depths 2 and 1 could also give an odd remainder.

## Which primes can carry a mark?

For any p≠5,13 the residue degree upstairs at d is
ord_{d/p^{v_p(d)}}(p), even if p|d. This is a multiple of ord_65(p).
An odd ideal valuation of B can only occur at a split p with
ord_65(p) odd: if p is inert then χ(p)=−1 and at least one of its
orders modulo 5 or 13 is a multiple of 4. The relative residue degree
is then even after division by 2. If p splits but ord_65(p) is even
the relative degree is already even. This proves the stated classes
for any odd exponent of R (the norm of B differs by a square) and
also for every odd exponent of g (at a split prime the smaller
label depth is the content depth, and at an inert prime the single
depth is even). Both sign tests exclude 2,5,13 from R because B
is a unit at all three.

In particular, if W is square and C* is square, then
(−10/g)=(26/g)=−1. As (5/g)=(13/g)=1 by those prime classes, this
forces g≡5 mod 8. This is a **two-label collision**, not merely
a large valuation at one label: a prime with odd exponent in g has
positive depth at both split labels. More precisely at least one
such p has (2/p)=−1. Under these same hypotheses R is square,
so the difference in the two depths is even, and both depths are
odd at each odd-exponent prime of g. Thus in every tested block either a rational
odd valuation in R is shared with X, or a two-label collision
with a mandatory content sign occurs, if the full product is square.
This two-label obstruction is not realizable by inverse pairs alone.
At each odd label depth at least one d in the block has a contact at
a place over that label. In a common algebraic closure of the residue
field, project its root to order 65 by raising to d/65. The two
projections have the form z and z^u, with z primitive of order 65
and χ(u)=−1, because the two restrictions to E are different. This
still holds at p|d since p∤65. Thus the order of u mod 65 is divisible
by 4, and z^u is not z raised to ±p^k for any k. An inverse pair or
its Frobenius translates cannot account for both labels.

## Exact control at n=325²

This example is strict Q3 but **below** the residual lower cutoff.
For J={65} the exact relative norm computed by cyclic multiplication
has content g=1 and R=W_65 of bit length 7,316,777. Both Jacobi
signs on R are negative. Among all p≤n in the necessary classes,
331 have leading band b≥2; all others are monomials. Only p=33931
has a contact of order 65. At this prime b=3 and
gcd(H₃, X^n−1)=X+1596, H₃(1)≠0. As p∤n, this is the sole stationary
contact over the **full** product. Its root 32335 has order 65 and
Teichmüller lift 474625232 mod p². Direct summation gives
p F_n(lift)≡31801p mod p²; L/p is a p-unit. Thus
v_p(W)=v_p(W_65)=1, not a statement that the rational discriminant
itself has positive valuation at this below-degree prime.

At that root the chosen t label is 17464, with characters +1 for t
and −1 for t+4. Indeed t=2+∑_{χ(i)=1} ζ_65^i, by the quadratic
period relation μ(65)=1, or by the explicit polynomial check.
The label at any p|R is t=−a/b mod p, since b is invertible there.
A second directly certified prime is p=1886821>n. Here
gcd(F_n mod p, (X^n−1)/(X−1))=X+1427098, root 459723 of order 65.
The lift 2600703958715 satisfies F_n(lift)≡1612839p mod p².
Consequently v_p(W)=v_p(W_65)=1 and the discriminant valuation
itself is 1. Its t label 27268 gives the **same** characters (+1,−1).

To verify the remaining range, sieve the three residues 1,16,61 mod
65 between n (exclusive) and 10^9 (inclusive). Each candidate
progression has step 130 after discarding the even terms. Mark all
multiples of primes up to the square root of the upper bound; the
lower endpoint is already larger than these sieving primes. The
3,176,820 surviving primes are multiplied in batches and intersected
with R by exact gcd. The sole common prime in this range is 1886821.
Since g=1, the two signs on R remain negative after the two
identified primes' contributions have cancelled. Thus for **each**
probe there is a prime above 10^9 of odd valuation in W_65 on which
its character is negative. They may be the same prime. Survival of
this extra support against the other packets is not established.
Neither X nor the two common divisors was computed in this example.

Replay with Python 3.12.16, python-flint 0.9.0:

    python3 Yamamura/Research/check_mixed65.py --full

Omit --full for the finite 13-band, below-degree checks and direct
verification at 1886821 without the full norm and upper sieve.
The next obstruction in #871 is to exclude the actual two-label
and external marked compensation simultaneously, or to discover
an independent non-cancelling mark on every residual root.
## Optional sharper replacement for saturated overlap

One may keep even complementary exponents without factoring either input.
Start with bases R and X, tagged by (1,0) and (0,1) respectively. Drop
bases 1 and merge identical bases by adding tags. For distinct bases a,b
with h=gcd(a,b)>1, replace them by a/h and b/h carrying their original
tags, and h carrying the sum of the tags. Repeat. The product of the
distinct bases decreases by a factor of at least two per step, hence
this terminates with pairwise coprime bases and

    R=∏ b_i^u_i,   X=∏ b_i^v_i.

Replace the overlap in **both** Jacobi tests by

    C† = ∏_{u_i and v_i both odd} b_i.

Then C† divides gcd(R,X). At each p with p|b_i, both exponents are
multiplied by v_p(b_i), so v_p(R/C†) is odd exactly when v_p(R) is odd
and v_p(X) even. This remains true even though b_i need not be squarefree.
If W is square, R/C† must be square, as required. If either test fails,
the witness is an odd exponent of R, hence has the prescribed splitting
conditions, and its exponent in W is odd even if it occurs in X.
For example at X=R², C†=1 by parity while saturation removes all of R.
These tests can be run alongside saturation; neither detects every
nonsquare, since signs at different places can cancel.

Use Python 3.12.16, standard library:
`python3 Yamamura/Research/check_parity_intersection.py`. The arithmetic
routine is checked independently by trial division for all 65,536
ordered pairs 1≤R,X≤256; these are not tests of harmonic norm values.
