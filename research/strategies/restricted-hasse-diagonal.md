# Compress each complete collision sign to one dyadic count and a Jacobi product

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7650209260). Exploration at `target`; follows #693, #697, #765, #766 and #770. No endpoint, proof graph, or toolchain change. This is an exact reduction, not yet the all-degree exclusion.

## Arbitrary odd support; no equal-depth hypothesis

Let (B=langle a_1,dots,a_m
angle) be a nonsingular rational diagonal form. Square-scale each coefficient to a nonzero integer. Given any odd positive support integer (C), split (a_i=u_i v_i) with (u_i>0) containing exactly the full prime powers of (|a_i|) at the primes dividing (C), and (v_i) signed and coprime to (C). Extract (u_i) by repeated gcd/division, with no factoring or squarefreeness requirement on (C). Put (S=prod_i u_i, T=prod_i v_i, r=#{i:u_iequiv3mod4}). Write (J) for the Jacobi symbol (denominator 1 gives 1). Then the exact restricted product of Hasse signs is
```
prod_(p|C) epsilon_p(B) = (-1)^binom(r,2) * J(T | S) * prod_i J(v_i | u_i).
```
In particular, if the determinant has even valuation at every prime of (C), then (S) is a perfect square and
```
prod_(p|C) epsilon_p(B) = (-1)^(r/2) * prod_i J(v_i | u_i).
```

To prove the first identity, expand ((u_i v_i,u_j v_j)_p). The ((v_i,v_j)_p) contributions are trivial at (pmid C). The product of ((u_i,u_j)_p) over (pmid C) equals its dyadic Hilbert symbol by global reciprocity: the real sign is positive by positivity, and both entries are units at odd primes outside (C). Hence the total inner part is ((-1)^{inom r2}). The two cross parts combine to (prod_iprod_{j
e i}J(v_jmid u_i)) by the odd Hilbert formula; multiplying the missing diagonal terms gives (J(Tmid S)). Each missing sign is its own inverse. If (S) is square, the Jacobi factor (J(Tmid S)) is (+1), and (r) is even because (Sequiv1mod4); then (inom r2equiv r/2mod2).

Thus after a diagonalization the sign needs only one support saturation and one Jacobi symbol per line in the even case, plus counting modulo four. There is no chart failure, no matching of contact depths, no separability assumption at degree primes, and no need to compute pairwise Hilbert symbols. #693 already gives a different factorization-free restricted Hilbert recursion using leading minors; the new identity is the collapse to one dyadic count and **one** off-support diagonal Jacobi product. Compared with #770 it handles arbitrary mixed contact structure and ramified primes, at the potentially higher cost of rational diagonalization.

## Actual pair and the unresolved arithmetic obligation

Use (C=gcd(W,J_1)) from #697, with (W,J_1) the constant and linear coefficients of the actual critical pencil. Its odd support is the complete collision set for both harmonic forms. Use the two cyclic Hankel Gram matrices of #693. Their determinants are (nW) and (W), so both have the discriminant's squareclass for odd square (n). If the saturated part of (W) is not a square, an actual collision has odd determinant valuation. If the saturated part is a square, the same simplified formula applies to **both** full forms. All-local-square implies this even branch, but the even branch alone does not imply all-local-square (the actual 25 control has a nonsquare unit).

Consequently the old two targets are precisely the two conditions that the respective diagonal Jacobi products equal ((-1)^{1+r_U/2}) and ((-1)^{r_V/2}), when the discriminant has even valuations at the collision support. This is a concrete global arithmetic reformulation, not an asserted incompatibility. In strict Q3, mismatch of either equality forces an odd-valuation prime outside the collision set by #693, regardless of whether all units at collisions are squares. The sign tests and the support-square test do not reject the simultaneous scenario in general.

## Replay

```sh
python3 Yamamura/Research/check_restricted_hasse_diagonal.py --large
python3 scripts/verify.py
```

Python needs python-flint. It compares 512 signed, mixed-depth examples with direct per-prime Euler/Hilbert calculations including arbitrary repeated support powers. It independently constructs the actual critical pencil and the two full cyclic Hankel Gram matrices at degrees 25,49,81 and (with `--large`) at 225, checks both determinant identities, and compares the aggregated signs against direct local Hilbert arithmetic. The zero-diagonal controls exercise fraction-free basis changes. Lean checks removal of the square Jacobi denominator and the dyadic parity; the local/global Hilbert formula and harmonic bridge are written proofs.

The next mathematical step is to exploit the fact that the two Gram matrices are the original harmonic form and its exact (1-X) moment modification; the reduction is valid for arbitrary forms, so computing the products alone is not a uniform incompatibility argument.

## A pointwise support constraint from the actual harmonic coefficients

Let h=(n−1)/2. For 1≤i≤h let U_i,V_i denote the two leading
principal determinants of order i. In this whole first half the
cyclic moment needs no wrap, except for the literal constant
term 1 in the (0,0) entry. Reverse the monomial order. After
dividing the matrices by L, their entries are the positive
Jacobi moments for U and the negatives of the positive Jacobi
moments for V, in each case with an added 1 in the bottom
right entry. Explicitly the respective weights are
`t^(n−2i−1) (1−t)^2` and `t^(n−2i) (1−t)` on [0,1].
These follow from the beta integrals for the second and first
differences of 1/k, respectively.

For a weight t^alpha(1−t)^beta let H_i be the order-i moment
determinant. The monic Jacobi squared norms, from Rodrigues'
formula and integration by parts (or the classical Jacobi
norm formula), are
```
h_j= j! (j+alpha)! (j+beta)! (j+alpha+beta)!
     / ((2j+alpha+beta+1) ((2j+alpha+beta)!)^2),
H_i=prod_(j<i) h_j.
```
For a direct derivation set w=t^alpha(1−t)^beta and use
w^(−1) times the j-th derivative of
t^(alpha+j)(1−t)^(beta+j). Its leading coefficient is
(−1)^j (2j+alpha+beta)!/(j+alpha+beta)!.
Integration by parts j times against t^j reduces to
(−1)^j j! times the beta integral with parameters
j+alpha+1 and j+beta+1; the endpoint terms vanish.
Dividing by the leading coefficient gives h_j.

The bottom right inverse entry is 1/h_(i−1), by the
cofactor formula. Thus the determinant lemma gives exactly
```
U_i = L^i H_i(alpha_U,2) [1 + n C(n−1,i−1) C(n−1,i+1)]
V_i = (-1)^i L^i H_i(alpha_V,1) [1 − n C(n−1,i−1) C(n−1,i)].
```
All the displayed factorials and integer prefactors use
numbers at most n. In particular the rational prefactors
are p-adic units at every p>n. Write A_i,B_i for the two
square-bracket expressions respectively. The binomial recurrence gives
```
(i+1) A_i + (n−1−i) B_i = n,
(n−i) A_i + i B_(i+1) = n.
```
Hence a prime above n never divides corresponding first-half
minors, or U_i and V_(i+1) when both are in the first half.
There also cannot be adjacent divisible minors within either
first-half chain: eliminate their rank-one terms to obtain
−n(n−2−2i) for U, and −n(n−1−2i) for V, each nonzero
modulo any p>n at 1≤i<h. These are constraints on the
**actual rational forms**, not on possible model profiles.

One consequence at every actual above-degree collision
with even determinant valuation: at least one of the two
forms has a unimodular leading block of order h. After
taking its integral Schur complement, the corresponding
Hasse sign comes from that complement alone. The leading
block has trivial Hasse sign (all unit entries), and its
cross symbol with the complementary determinant is trivial
since its determinant is a unit and the total valuation is
even. The other sign and the trailing half are not controlled
by these binomial identities. In particular this does not
exclude (−,+).

## Complete coupled minor chains with no dense pivot fallback

The first h leading U minors are positive by the weight
description. The full real signature of U is (h,h), since
every complex conjugate factor gives one positive and one
negative direction, and the weights are nonzero. Thus the
Schur complement of the first h entries is negative definite,
and every U leading minor is nonzero, with sign alternating
after h. The weights are nonzero for these polynomials because
MF has only X^M modulo 2, where M is the largest dyadic power
at most n, and G has unit constant term.

Let ell be the V moment functional and ell_U=(1−X)ell,
meaning ell_U(P)=ell((1−X)P). Let P_i be the monic
orthogonal polynomials for ell_U, D_i the U leading
determinants, and Q_i=D_i P_i. The first h signs and full
signature just proved make the three-term recurrence valid
at every step. Set d=ell_U(X^i Q_i), e=ell_U(X^(i+1) Q_i),
c=[X^(i−1)]Q_i (0 for i=0). With Q_-1=0,Q_0=1,D_0=1,
```
D_(i+1)=d
D_i^2 Q_(i+1) = (D_i*d*X - D_i*e - c*d) Q_i - d^2 Q_(i−1).
```
The norm ratio is h_i/h_(i−1), where h_i=d/D_i, and the
coefficient of P_i in X P_i is e/d+c/D_i by orthogonality.
Clearing denominators in the three-term recurrence gives
the formula. Each division is exact by the moment
determinant expression for Q_i. At full order m=n−1,
Q_m=D_m G.

For the *other* chain, exactly
```
V_(i+1) = ell(Q_i).
```
Indeed in the V determinant change row polynomials to
`(1−X),(1−X)X,...,(1−X)X^(i−1),1`, a determinant-one change,
and replace the last column polynomial by P_i. The top-right
block is zero by orthogonality and the bottom right is
ell(P_i), proving the assertion. Equivalently this is the
inverse Christoffel moment identity.

There are no two consecutive zero V leading minors.
For i≥1, ell_U(P_i)=0 implies ell(X P_i)=ell(P_i).
Consequently the numbers ell(P_i) themselves satisfy
the recurrence with coefficient (1−alpha_i) and nonzero
subdiagonal coefficient −beta_i. Two consecutive zeros
would propagate to ell(P_0)=V_1≠0. At any zero V leading
minor the next one is nonzero, so the corresponding
pending two-by-two Schur block has zero first diagonal
entry and nonzero offdiagonal entry; it is a hyperbolic
plane, which can be represented by (1,−1). Otherwise use
the ratio of successive leading minors. This computes both
Hasse diagonals via one moment recurrence in O(n²) scalar
operations and with no fallback to dense elimination.
This is a scalar-operation count, not a bit-complexity claim.

The exact replay compares both chains with direct integer
Gram minors, the closed Jacobi-moment formula, and the
independent critical pencil. The Lean module checks sign
compression, zero recurrence descent and the cross-factor
divisibility identity. Beta norms, form inertia,
Hasse reciprocity and the trace-form bridge are written
mathematics. The prescribed-degree global exclusion remains open.
