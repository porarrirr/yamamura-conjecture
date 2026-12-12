# Frobenius–inversion support caps, and why the odd quotient cannot be dropped

Refs #1 ([scope 7573472716](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7573472716)),
#208/#306/#320/#513. Mathematical research, exploration. #208/#306 use
finite differences for second-band characters and #513 gets sharp septadic caps. Here the residual quotient is extracted from each
actual root of an arbitrary leading-band polynomial. The original explicit 19-adic specialization at 63928a0 used the
wrong harmonic coefficient and is withdrawn (see #515). Below, the
correct polynomial gives an independent uniform theorem for a
positive-density set of primes.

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

## Corrected band-3 theorem: positive-density odd quotients

Take p>3 with
```
 p = 1 mod 9,        (13/p) = -1,        3^((p-1)/3) != 1 mod p.
```
The actual band-3 polynomial is K_3(X)=X²+(3/2)X+3,
since 3*(1+X/2+X²/3)=X²+(3/2)X+3. Its discriminant
is -39/4. The condition p=1 mod 3 implies -3 is a
square mod p (the discriminant of the split third
cyclotomic polynomial), so K_3 is irreducible.
This specifically corrects the previous X²−2X+3
calculation at p=19. In particular the old claimed
locally square control (4715*4429)² is withdrawn; #515
gives its actual nonsquare unit 12 modulo 19.

Let alpha be a root in F_(p²), M=p²−1, u=1+M/3 in
(Z/MZ)^*, and w=alpha^(M/3). The norm of alpha is 3, so
w=3^((p−1)/3) is a nontrivial third root of unity in F_p.
Since 9 divides M, u²=1+2M/3 modulo M and u has order 3.
It follows that alpha^u=w*alpha and alpha^(u²)=w²*alpha.
Writing B_i=N(w^i*alpha−1), we have
```
 B_i = 3 w^(2i) + (3/2) w^i + 1
 B_1 B_2 = 13/4.
```
Indeed 2 B_1 = −4−3w and 2 B_2 = −4−3w², so
(2 B_1)(2 B_2)=16+12(w+w²)+9w³=13. Thus the
two translated signs are opposite. This proves a
nonconstant actual 3-cycle, uniformly for every such p.
The cases p=19 and p=29 in #515 were finite examples;
the argument here supplies a simultaneously specified
positive-density set. It does not assert this sufficient
criterion characterizes all primes with an odd cycle.

Put f(t)=chi(N(alpha^t−1)) on (Z/MZ)^*. Choose distinct
primes q_i=u mod M and d=product(q_i), for any desired
positive j divisible by 3. There are infinitely many
q_i by Dirichlet's theorem. With T translation by u,
the bit of actual R_d is (1+T)^j f(1). For positive j
divisible by 3 it equals f(u)+f(u²)=1. Now let
s=d*r with r=1 mod (p*M*d). The product over conductors
with exact support {q_1,...,q_j} is nonsquare as well:
for each q_i, summing over its allowed exponents 1,2
telescopes to 1+T². The cube of that difference is
again T+T². But n=s²=1 mod M. The complete discriminant
has normalized local class N(G_n(alpha)), where
G_n=(X^n−1)/(X−1); here it is 1. To see the formula,
use F'_n=G_n, the square prefactor n (and positive
discriminant sign factor for odd squares), then the
leading band reduction above. The K_3-root order cannot
divide n since n is a unit modulo M and the root is
not 1. Thus this is a p-adic square with no singular
unit corrections. For any fixed p,d there are
arbitrarily large such degrees in strict Q3 and band 3:
integer rotations by log_2(p) are dense by irrationality.
Place (7/2)*p^e in a closed interior fraction of Q3
infinitely often. An interval of positive relative width
around this center lies in both bands, and its square-root
interval divided by d has unbounded length. It contains an
r in the prescribed progression. Consequently no uniform
support cutoff, even for one such p and a locally square
degree, is possible. This is not a counterexample to Yamamura.

## A paired, degree-dependent witness criterion

For the same p and any two band-3 odd squares n_1,n_2 with
n_1=u and n_2=u² modulo M, respectively, *exactly one*
discriminant is nonsquare at p. Indeed their normalized
units are B_1/B_0 and B_2/B_0, so their product has
the nonsquare class of 13. Both residue classes contain
arbitrarily large strict-Q3 band-3 odd squares, as u and
u² are squares of units, using the same interval argument.
Equivalently, if n occupies one of the two residue classes,
a single field Euler evaluation decides which. This can
transfer a checked local witness or failure to all degrees
in one of the paired classes; it is not a universal selector.

## Density of eligible primes

Apply Chebotarev to
```
 L = Q(zeta_9, cuberoot(3), sqrt(13)).
```
The cyclotomic field has degree 6 and its only quadratic
subfield is Q(sqrt(−3)). The real cubic radical generates
a nonnormal cubic field, so is not in an abelian extension
of Q. Over Q(zeta_9), adjoining it gives a cyclic extension
of degree 3, since the base contains the cube roots of unity.
Adjoining sqrt(13) then gives an independent degree 2:
it is not in the cyclotomic field and cannot lie in an
odd-degree extension of that field. Hence [L:Q]=36 and the
kernel over Q(zeta_9) is C3 times C2. Of that kernel the
required Frobenius elements are the two nontrivial cubic
elements with nontrivial quadratic coordinate. For an
unramified p their descriptions are equivalent to the three
displayed elementary conditions: the cyclotomic piece gives
p=1 mod 9, the quadratic piece gives (13/p)=-1, and the cubic
residue condition follows by reducing Frobenius of cuberoot(3)
and taking its ratio to the radical. The two-element set
is conjugacy stable. Its natural density among primes is
2/36 = 1/18. Chebotarev is used for the supply of primes,
not to conclude that a prescribed n meets the paired class.

## Replay

Run `python3 Yamamura/Research/check_frobenius_inversion_support.py`
with SymPy. The test derives the leading coefficient from
the original harmonic coefficients, checks the two norm
signs in the quadratic field, replays complete mixed support
for actual Q3 examples, and checks bounded original-polynomial
resultants independently. Lean checks the universal
polynomial product after clearing denominators, the affine
invariance, the period-three identity and the corrected
19-adic coefficient. The Chebotarev and general local-field
bridges are mathematical arguments, not Lean declarations.

## Lean verification status

`Yamamura.Research.FrobeniusInversionSupport` compiles under Lean 4.36 and is kernel-checked: affine invariance of translation differences, iterated difference periodicity, the cleared cubic-translate norm product `13/4`, corrected coefficient and old root failure certificates, and three-cycle pair sign arithmetic. Registered as graph node `frobenius-inversion-support-input`. Chebotarev density and local-field bridges remain prose arguments.
