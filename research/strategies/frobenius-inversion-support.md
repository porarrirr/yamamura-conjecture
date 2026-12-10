# Frobenius–inversion support caps, and why the odd quotient cannot be dropped

Refs #1 ([scope 7573472716](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7573472716)),
#208/#306/#320/#513. Mathematical research, exploration. #208/#306 use
finite differences for second-band characters and #513 gets a sharp cap
in one septadic band. Here the residual quotient is extracted from each
actual root of an arbitrary leading-band polynomial. A nontrivial odd
quotient can invalidate any cap even on actual locally square Q3 degrees.

## Rootwise regularization and support theorem

Let p be odd, e>=1, p^e<=n<p^(e+1), b=floor(n/p^e), n odd, and
K_b(X)=sum_{i=1}^b (b/i)X^(i-1) in F_p[X]. Write R_d for the
actual resultant of F_n with Phi_d, for d>1 dividing n. Scaling by
p^(e phi(d)) is a square, and the reduction of p^e F_n is
(X K_b(X)/b)^(p^e). Its monomial norm is 1 and the scalar has
even norm exponent. Consequently, when Res(Phi_d,K_b) is nonzero
mod p, the squareclass of R_d in Q_p is the unit bit of this
resultant. The power p^e is odd. Swapping polynomial arguments
does not introduce a sign, since phi(d) is even. For p|d write
d=p^a d0, p not dividing d0: mod p, Phi_d=Phi_d0^phi(p^a).
Thus every nonsingular p-ramified conductor factor is locally
square; this makes no assertion about a singular factor's unit
after division by its valuation.

For d prime to p, fix a nonzero root alpha of K_b in F_(p^f),
of multiplicative order m, with bit function chi for the
quadratic character on F_(p^f). (K_b has nonzero constant.)
For t|d put
```
 c(t) = alpha^t-1            if m does not divide t,
 c(t) = t/alpha              if m divides t.
 f(t) = chi(c(t)) in F_2.
```
The value in the second line is the coefficient of X-alpha in
X^t-1. Because p does not divide t, this is a simple zero.
The leading coefficient of Phi_d at alpha, in parameter X-alpha,
is the product of these c(t) with exponents mu(d/t). This follows
by taking leading Laurent coefficients in the Möbius product;
it remains valid when some denominator vanishes at alpha. The
order in that product is 1 iff d=m, and 0 otherwise, either
by the same Möbius sum or by the separability of X^d-1.
In particular if d is not m the actual bit of Phi_d(alpha) is
```
 sum_{t|d} mu(d/t) f(t)  (mod 2).
```
For the rational resultant, sum this over the Frobenius orbits
of K_b roots, with their multiplicities, using the usual identity
chi_p(N_(F_(p^f)/F_p)(z)) = chi_(p^f)(z). Singular orbits are not
covered by the resulting p-adic square criterion.

Write d=d_m*d_c with d_m supported on the primes dividing m
and gcd(m,d_c)=1. After fixing any t_m|d_m, the d_c sum is a
product of translation differences, one for each distinct
q|d_c, applied to u -> f(t_m*u) at
u=d_c/rad(d_c), with translations u -> q*u. For odd exponents
t_m*u and m not dividing t_m, the profile is a function on
U=(Z/mZ)^*. If m is odd, lift every residue to an odd integer;
the formula does not depend on the lift. Translation by p fixes
the bit by Frobenius, and inversion translation t -> -t changes
it by the constant chi(-alpha), since t is odd. Thus *any first
difference* is a function on G=U/<p,-1>. If chi(-alpha)=0, the
original profile already descends. In the sector m|t_m the
formula instead uses t/alpha, so any first difference is just
chi(q), and any two differences kill that sector. This also
handles m=1; treat all terms as belonging to that sector.

Let P be the Sylow 2-subgroup of G, decomposed as
product C_(2^e_i), and C=sum_i (2^e_i-1). If r=omega(d_c)>=2,
choose one difference to descend to G. Among the remaining
differences, count the q whose image in G has odd projection 1.
If such an image lies in P^(2^a), give it weight 2^a (a trivial
image kills the descended profile at once). If the weight sum
exceeds C, the orbit contributes zero. Indeed the group algebra
F_2[P] is F_2[x_i]/(x_i^(2^e_i)) via x_i=[g_i]+1, and the
difference of a 2^a-th power is a 2^a-th power of a difference.
The augmentation ideal to degree C+1 vanishes. All the other
differences commute. When chi(-alpha)=0 one may count all
unit-sector differences, without spending the first. In
particular a 2-group G gives a uniform support cap in d_c, at
worst max(1,C+1) distinct primes for a *nonzero* bit. This is a
rootwise criterion, not sufficient for unramified witness
selection. Its 2-primary hypothesis cannot simply be dropped.

## Actual counterexample to a support cutoff: p=19, band 3

Here K_3=X^2-2X+3=(X-7)(X-14) mod 19, of root orders 3 and 18.
Restrict to e>=1 and gcd(n,3*19)=1, so no conductor in the
product is singular. Choose j>=2 distinct primes q_i=5 mod 18,
and d=product(q_i). The root 7 profile is killed by two
differences (it is an affine bit on the two residues mod 3).
For 14, the quotient by +/-1 is a 3-cycle. In the order of
multiplication by 5, its representatives 1,5,7 have bits
(1,0,1); multiplication by 7 instead gives 1,7,13, bits
(1,1,0). Inversion changes no bit for 14 because both -1 and
14 are nonsquares. For rotation T on a 3-cycle and
Delta=1+T, Delta^4=Delta in F_2[T]/(T^3-1).
Thus the actual individual R_d is nonsquare exactly when
j is 0 or 1 mod 3 (for j>=2).

Now require n=s^2 with v_(q_i)(s)=1. For a nonempty subset S
of the q_i, multiply all actual R_c whose exact support is S
(each chosen prime can occur to exponent 1 or 2). Summing the
two one-prime differences replaces translations by q and q^2
with the terminal difference 1+T_(q^2). Therefore the root 7
is neutral, and the root 14 uses the second three-cycle. For
k=|S| the **whole support block** is nonsquare exactly when
k is 2 or 0 mod 3. In particular all singleton blocks are
square but exponentially many distinct mixed blocks are
negative: at least 2^(j-2), since any subset of j-2 primes can
be augmented by zero, one or two of the remaining primes to
have size 2 mod 3.

For s=d*r with r=1 mod 18 and gcd(r,3*19*d)=1, the full
local bit is the bit of G_n(7)G_n(14), where G_n(X) is
(X^n-1)/(X-1). The root 7 always contributes zero since
n=1 mod 3. The root 14 contributes exactly when n=13 mod 18,
i.e. j=2 mod 3. For arbitrarily large j divisible by 3 the
full discriminant is therefore a square in Q_19 while both
a genuine individual conductor and an entire block of
support j are nonsquares there.

There are arbitrarily large strict-Q3 degrees in each such
construction. Take the q_i by Dirichlet's theorem and, for
arbitrarily large e, arrange 3.5*19^e/2^k in a strict closed
subinterval of (3/2,7/4), using irrationality of log_2(19)
and density of its integer rotations. An interval of
positive relative width around 3.5*19^e then lies in both
desired bands. The square roots of that interval have
length tending to infinity. Choose s=d*r there with
r=1 mod (18*19*d). This also ensures v_(q_i)(s)=1.
The choice of t/r beyond the distinguished primes does not
enter any of the associated exact support blocks.

As a concrete cancellation control, n=(4715*4429)^2
=436088621080225 has a nonsquare conductor 4715, and
its exact support block on {5,23,41} is also nonsquare;
the product over *all* conductors is square in Q_19. This does not assert
that the global rational discriminant is square. This also
does not rule out any cutoff restricted to septadic band 3.

## Verification and next obligation

Run `python3 Yamamura/Research/check_frobenius_inversion_support.py`
(Python 3.12.16/SymPy 1.14.0): PASS, 572 direct cyclotomic
evaluations and 246 exact support-block checks across six
strict Q3 controls. Targeted Mathlib cache, eight repository
tests, and the complete local verifier (4,196 Lake jobs,
both kernel replays) passed under Lean 4.36.0. The Lean
file verifies the invariant first difference, Euler signs,
and the periodic difference sequence; the general polynomial and local-field
bridges are paper arguments. Next: exploit the explicit
odd-quotient block pattern or an independent norm projection
rather than assume enough conductor primes force a square
factor in arbitrary bands. A uniform degree-adaptive witness
for strict Q3 is still open.
