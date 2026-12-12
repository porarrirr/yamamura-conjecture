# Hereditary odd-support seeds under variable ramified prime-square inflation

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7648103348),
target/exploration. Related to #45, #483, #571, #609, #631 and #735.
This does not modify the target, selected route, graph or verifier.

## The inheritance and avoidance theorem

Write G_m=(X^m−1)/(X−1), H_m=sum_(1<=j<=m) X^j/j,
F_m=1+H_m and L_m=lcm(1,...,m). Define integers

    C_m = Res(G_m,L_m H_m),    W_m = Res(G_m,L_m F_m).


Both are positive: the affine value is nonzero at stationary roots
by the known irreducibility and conjugate pairing. For the homogeneous
value at z^m=1 the real part of H_m(z)/z is strictly positive, since

    H_m(z)/z = integral_0^1 (1-t^m)/(1-tz) dt

by summing the finite geometric progression. The numerator is
positive for t<1 and Re(1/(1-tz))>0 there.

Let m>1 be an odd square with **C_m nonsquare**. Fix an exponent
a≥1 and any finite set S of primes. Then there are infinitely many
primes p>m, outside S, such that n=m p^(2a) satisfies all of:

1. n is in strict Q3.
2. Both C_n and W_n are units at p with **negative** quadratic
   character there. In particular n is itself another homogeneous seed.
3. Neither C_n nor W_n is divisible by any prime of S.
4. The actual rational discriminant of F_n has odd valuation at
   a prime outside S and different from p.

The applicable new primes have positive lower relative density.
More precisely, among the primes satisfying the fixed Q3 and
Band-1 conditions used below, **half asymptotically** give a
negative local character at the new ramified prime; half give a
positive one. This is relative density for each fixed m,a,S.
It does not assert a density among all odd-square degrees.

Consequently one can recurse from a certified seed to obtain
strict-Q3 odd squares with arbitrarily many distinct prime
divisors and genuine rational odd witnesses escaping any
prescribed finite prime sets. The ramified prime p itself is
a *unit* nonsquare witness, not the odd-valuation prime.
Those odd valuations are eventually beyond every fixed cutoff
along a suitable recursive family, but we do **not** claim that
they exceed the varying degree. The criterion also does not
prove that every prescribed odd square is a seed.

## Exact ramified identity

For an odd prime p>m set P=p^(2a), n=mP. Because m<p, P is the
largest p-power ≤n. Both normalized polynomials p^(2a)H_n and
p^(2a)F_n reduce to H_m(X)^P modulo p: only harmonic indices
that are positive multiples of P survive, and the affine
constant becomes zero. In characteristic p,

    G_n = G_m^P (X−1)^(P−1).

By resultant multiplicativity the unscaled residual norm is
C_m/L_m^(m−1) multiplied by H_m(1)^(P−1) in F_p.
For precision, before cancelling Frobenius powers the expression
is Res(G_m,H_m)^(P^2) * H_m(1)^(P(P−1)). Prime-field Frobenius
fixes both residues. If p does not divide the numerator of
H_m(1), the extra identity-root multiplier is nonzero and
its exponent is even. Multiplication by L_n/P on every one
of the n−1 factors adds only a nonzero square because n is odd.
The denominator L_m^(m−1) is likewise a square. Thus, away
from finitely many excluded primes,

    (C_n/p) = (W_n/p) = (C_m/p),

and both resultant values are units. This also proves that if
C_m is a square, this particular ramified unit test cannot be
negative for any of the allowed p. It is the **homogeneous** seed
that controls the large ramified sign, not W_m.

There is a cheap source of some homogeneous seeds. Since
L_m F_m − L_m H_m = L_m, we have W_m≡C_m mod L_m by integral
resultant functoriality. Any known *unit* nonsquare witness
for W_m at a prime ≤m therefore also certifies the homogeneous
seed. This argument is not valid for a local valuation test
that uses deeper digits, nor for a large auxiliary prime that
does not divide L_m.

This links the original Galois question to the homogeneous
cofactor without pretending the two discriminants are the same.
The primary [Cullinan–Gajek-Leonard paper](https://math.colgate.edu/~integers/z39/z39.pdf),
Theorem 5, uses a related ramified reduction for nonsquare degrees
mp with an odd valuation of the prefactor. Here n is an odd
square and the prefactor n L_n^(1−n) is a square; the decisive
information is instead a negative quadratic character of the
normalized resultant. #483 uses the positive/split progression
to evade ramified-only selectors; selecting the negative
progression gives a separate conclusion.

## Force all prescribed low primes into Band 1

Because C_m is a nonsquare positive integer, (C_m/p) is a
nonprincipal quadratic character on the reduced residue classes
of a fixed modulus D. Enlarge D to exclude the finite bad
primes of the preceding paragraph. Half of its reduced classes
are negative (and half positive). It remains to impose the real
size conditions simultaneously without assuming any unproved
independence among logarithms.

Include 2 among S for the band argument. For a real parameter t,
consider the continuous torus flow (t/log l mod 1) over l in S.
Its closure is compact. Returns to any fixed neighborhood of
zero are relatively dense: translates by finitely many flow points cover the closure;
subtracting those finitely many times gives a return within
bounded distance of any real time. Use a
smaller neighborhood first, and shift the real t by log(13/8).
At each sufficiently close return, all normalized ratios lie
in a fixed interval (3/2,7/4), including the dyadic ratio.
There is a real interval of t of fixed positive width around
each such hit, and the hits have bounded gaps. Therefore
all odd l in S are in Band 1, and at l=2 the degree is strict Q3.
The argument works even if some reciprocals 1/log l are
rationally dependent.

Put t=log m+2a log p. The allowed intervals in p have fixed
positive relative width and are relatively dense on the
logarithmic scale. By the fixed-modulus prime number theorem
in arithmetic progressions, a single favorable AP already
supplies a positive lower relative density of all primes, for
each fixed m,a,S. For the half assertion, the elementary band
inequalities have only a bounded number of endpoints per unit
interval of log p (each boundary is one of finitely many
arithmetic progressions). Apply PNT in AP on the endpoints of
the disjoint allowed intervals. The total error is o(X/log X):
above sqrt(X) the endpoint-weight sum of y/log y is
O(X/log X) by geometric strips, and smaller endpoints contribute
o(X/log X) by their logarithmic count. Thus each reduced class
has the same fraction 1/phi(D) among the admissible primes.
Divide by the positive lower bound just proved.

For every l in S the L-cleared leading row is a monomial in
Band 1, so its resultant with G_n is a unit even if l divides n.
At the new ramified p the cleared resultant is a unit and has
negative character. W_n>0, and the Jacobi symbol of its prime
factorization at p equals −1, so some prime divisor has odd
valuation; it is outside S and distinct from p. This is a real
rational prime, not just an odd valuation in a cyclotomic ideal.
Taking S to include all old degree primes makes the witness
coprime to the entire new degree. Taking S to contain longer
initial prime segments at each step makes the witnesses
unbounded along a recursively constructed square-divisibility
chain. The recursive choice works because C_n is nonsquare.


## Remove the seed hypothesis for one-prime inflations

There is a second selector that does **not** require C_m to be
nonsquare and does not use the new ramified prime for its negative
sign. For every odd square m>1, every fixed a≥1 and every finite
prime pool S, there is a positive lower relative density of primes
p giving n=m p^(2a) in strict Q3 with both C_n,W_n units at every
prime of S and an odd rational discriminant valuation outside S
and outside the divisors of n. In particular any prescribed odd
square core can be extended by just one new prime. One may then
use the hereditary ramified result above at further steps.

To prove this, first find an arbitrarily large **real reference
size** X_*, with strict Q3 and Band 1 on S, by the simultaneous
near-zero return and fixed log shift. Choose an auxiliary prime
r in the interior of (X_*/3,X_*/2) with

    (3(2^m+1)/r)=−1.

This integer is nonsquare, as it is 3 modulo 8 for m≥3. A fixed
negative-character AP and PNT give such an r for large X_*.
Choose X_* sufficiently large that r is not in S, r>m, and
r²>X_*. Thus r is in Band 2 **at the real reference size**.
There is no need at that size to have an integer degree or a
prime multiplier in an AP of modulus r−1.

Now hold r fixed. The target vector at log X_* belongs to the
closure of the **combined** continuous torus with clocks for 2,
S and r, by construction. Translates of its near-zero returns
give unbounded fixed-width log windows with bounded gaps
around that target. In these windows choose actual primes p
with p≡1 mod(r−1) by the fixed-modulus PNT AP. At n=m p^(2a)
we then have strict Q3, Band 1 on S, Band 2 at r, and n≡m
mod(r−1). The auxiliary r need not remain comparable to n:
higher r-bands at these later sizes are treated by Frobenius.

At any odd n in Band 2 for r>3 the normalized leading row is
H_2(X)=X(1+X/2). The root product over the nonidentity n-th
roots (with multiplicity) is

    Res(G_n,H_2) = (2^n+1)/(3·2^(n−1)).

The factor r-power from the leading Frobenius fixes the
residue of the resultant in F_r. The even exponent n−1 gives
the quadratic character of 3(2^n+1), identical to the chosen
negative character at m. Thus both C_n and W_n are units
nonsquare at r. Band 1 makes them units at S. Include the
old degree primes in S. The new degree prime p is also a unit
for both resultants once the finitely many prime divisors of
C_m or H_m(1) are avoided, by the earlier ramified formula
(with either sign). Therefore a full odd witness lies outside
S and the degree primes. The same fixed-ratio interval count
gives the claimed positive lower relative density.

This construction uses just **one** new prime in the degree;
the auxiliary r does not divide it. Its point is to choose
an auxiliary prime **before fixing the combined recurrence**,
so no rational independence of three or more reciprocal
logarithms is needed. Several prescribed auxiliary signs can
also be imposed by choosing separate primes r_i at the same
reference size and taking p≡1 modulo their lcm of r_i−1.
For the pure prime-square case m=1, a=1, choose instead
r≡2 mod 3 with (19/r)=−1, and p≡3 mod(r−1), a reduced class.
Then n=p²≡9 mod(r−1) and 3(2^9+1)=81·19 supplies the same
negative sign. This produces variable certified prime-square
degrees; it does not select a witness for each specified prime
square. The related large-degree density constructions in #611
use moving band probes and stronger cutoff rates, not this
fixed-reference compatibility step for a given core and pool.

## Exact controls and limits

* Seed **m=25** with p=1111812113311181 gives
  n=30903154382636859484193490369025, strict Q3 and Band 1 at
  every prime through 13. The homogeneous resultant modulo p
  is 1079934339496448, a nonsquare unit; H_25(1) is a unit.
  Hence an actual rational odd prime exceeds 13 and is not p.
* Seed **m=113²** at p=412670427844921037470771 distinguishes the
  affine and homogeneous cases: their residues are respectively
  280285851654349847595032 (square) and
  189630490978512265392177 (nonsquare), with H_m(1) nonzero.
* Seed **m=953²** has homogeneous packet residues 7976571599
  and 5939838470 at p=8316278261, with full negative character and
  nonzero identity residue. The first inflation has
  n=62812174117038020849349289, already strict Q3. This is an
  independent homogeneous control, not the affine result of #735.
* Two fixed-reference-window controls use m=25, r=31, p=1531,
  and m=1, r=11, p=7103. Both degrees have strict Q3, Band 1
  at 3,5,7, and Band 2 with negative full character at the
  named auxiliary prime. The second is the actual prime square
  50,452,609; neither control uses its new degree prime as the
  nonsquare auxiliary.
* Five directly expanded ramified resultants check the displayed
  congruence, including a singular identity counterexample at
  (m,p)=(3,11) if the identity unit premise is omitted.

Replay Python 3.12 and FLINT 0.9:

    python3 Yamamura/Research/check_hereditary_ramified_odd_support.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The large seed uses a division-free cyclic orbit with two
independent binomial evaluations. Lean proves the polynomial
multiplicity factorization and prime-field cancellation of the
identity unit; the analytic distribution and number-field
attachment are written proofs. The first unresolved general
obligation is to force a witness for an arbitrary specified
degree, especially a prime square without a tunable multiplier.
