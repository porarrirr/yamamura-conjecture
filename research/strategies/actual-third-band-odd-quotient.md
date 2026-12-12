# Repairing the odd-quotient obstruction with the actual harmonic polynomial

Refs #1 ([scope 7573733879](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7573733879)), #513/#514. Mathematical research, exploration. Corrects the actual-band specialization of #514, without challenging its abstract support argument. No Target, Result, selected-route, graph or verification changes.

## The coefficient issue and an exact reversal

In band 3 at an odd prime p>3 the monic nonmonomial part is

    K_3(X)=X²+(3/2)X+3.

At p=19 it is X²+11X+3, **not** X²−2X+3.
The latter is the polynomial checked with roots 7 and 14
in #514's example. Neither is a root of the actual K_3:
the residues are 15 and 11. Its discriminant 14 is a
nonresidue, so work in the actual irreducible quadratic,
with alpha the residue of X. Then Tr(alpha)=8,
N(alpha)=3 and alpha has order 360. The script checks
alpha^360=1 and excludes 360/q for q=2,3,5.

In the actual old control n=(4715*4429)^2=436088621080225
we have n=145 mod 360. For this n the class is represented
by N(G_n(alpha)) = 12 mod 19, a **nonresidue**, not a
square. The independent sum over all 242 actual conductor
bits agrees. The original individual factor 4715 and its
exact support block both happen to remain nonsquares;
what fails is the claimed local cancellation of the
whole discriminant at that degree. This is a coefficient
identification error, not a failure of a finite-field
calculation for the model polynomial or of Lean.

## Complete actual degree table at p=19, band 3

For an odd square n in band 3 with e>=1, p^e F_n
reduces to (X K_3/3)^(p^e). The derivative polynomial
is G_n=(X^n-1)/(X-1). Since alpha has even order,
neither quadratic root is an n-th root of unity;
the normalized resultant is a unit, even if 19|n.
Swapping the two polynomials, taking the scalar power
and dropping the monomial change no squareclass.
The local discriminant class is therefore represented by

    N(G_n(alpha)) =
      (3^n - S_n + 1)/15 in F_19,
    S_0=2, S_1=8, S_(j+2)=8 S_(j+1)-3 S_j.

Here S_j is the trace of alpha^j, and 15=N(alpha-1).
The n prefactor and p-scaling in the discriminant formula
are rational squares (including when n contains 19).
This is a normalized class representative, not the
unnormalized rational discriminant residue.

| n mod 360 | 1 | 9 | 25 | 49 | 81 | 121 | 145 | 169 | 225 | 241 | 265 | 289 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| representative | 1 | 3 | 14 | 9 | 10 | 15 | 12 | 3 | 8 | 7 | 16 | 11 |

The nonsquare rows are 9,25,81,121,145,169,225. This
covers every odd square in this band, without a restriction
on the number of conductor primes or on v_19(n).

## A certified three-cycle in the actual quadratic

For each unit t mod 360 write f(t) for the Legendre bit of
N(alpha^t-1). Put a=121; its square is 241 mod 360 and it
has order 3. Exact norms give the word

    (f(1), f(a), f(a²)) = (1,0,1).

Pick j distinct primes q_i=121 mod 360, and d=product q_i.
An actual factor R_d has bit (1+T)^j f(1), where T translates
by a. For j>=1 it is nonsquare exactly when j=0 or 1 mod 3.
For n=(d*r)^2 with r=1 mod (720*19*d), and for any nonempty
subset of k selected primes, sum the conductor bits over
exponents 1 or 2 on that exact support. The sum for each
prime telescopes, (1+T)+(T+T²)=1+T². The resulting block
is nonsquare precisely for k=0 or 2 mod 3. Thus all
singleton blocks are square and at least 2^(j-2) mixed
blocks are nonsquare for j>=2. For j divisible by 3,
n=1 mod 360, and the **full** discriminant is square
in Q_19 despite these actual nontrivial factors.

Dirichlet's theorem supplies arbitrarily many q_i in
this reduced residue class. For any fixed d, irrationality
of log_2(19) puts the center (7/2)*19^e into a strict
interior subinterval of Q3 infinitely often. A neighborhood
of positive relative width then lies in both desired
degree bands. Taking square roots and dividing by d yields
an r interval of unbounded length, so a representative
r=1 mod (720*19*d) exists there. This proves genuine
unbounded conductor support at **actual locally square**
strict-Q3 odd-square degrees and repairs #514's conclusion.

## Reusable sufficient obstruction

In a leading band with K(1) nonzero, let M be the least
common multiple of the actual K-root orders and use
f(t)=chi_bit(Res(K,X^t-1)) for t prime to M, with root
multiplicities retained. This resultant is a unit.
If a has order 3 mod M and f(a) differs from f(a²), then
for positive j multiples of 3 both (1+T)^j f(1) and
(1+T²)^j f(1) equal 1, whereas n=1 mod M gives full
unit class 1. This follows from (1+T)^3= T+T² and
the order-3 period on the nonconstant plane. The same
prime progression and strict band construction works.
Thus we recover an unconditional obstruction from
an actual odd quotient, not a model shift of K.

As an independent control p=29 has actual third-band
quadratic X²+16X+3 with order 280; a=81, a²=121 gives
word (0,1,0). The replay constructs a strict-Q3 square
with d=641*1201*1481 as a nonsquare conductor but
full local class 1. None of these auxiliary examples
is a counterexample to Yamamura.

## Reproduction and remaining gap

Replay `node Yamamura/Research/check_actual_third_band_odd_quotient.js`.
Hosted V8 PASS: 360 trace/norm checks, 150 independent
cyclotomic polynomials, all 242 factors of the old example,
501 exact support-block sums across seven new strict-Q3
controls, and the p=29 control.
`Yamamura/Research/ActualThirdBandOddQuotient.lean` adds
an ordinary `by decide` candidate for the corrected finite
seeds, order checks and table. Lean 4.36.0 compiles `Yamamura.Research.ActualThirdBandOddQuotient` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (build jobs incl. kernel replays of `Yamamura.Research.ActualThirdBandOddQuotient` and `Yamamura.Target`; import/axiom audit clean). The local bridges remain prose. First formal goal: the
corrected K_3 seed and the quadratic norm/finite-cycle
table, then the actual resultant bridge. The complete
band table does not provide a prime for every prescribed
degree; finding such a prime or controlling cancellation
at a degree-selected prime remains open.

## Lean verification status

`Yamamura.Research.ActualThirdBandOddQuotient` compiles under Lean 4.36 and is kernel-checked: the corrected multiplication-by-α coordinate action for `X²+11X+3` at 19, α-power tables in the order-360 cycle, quadratic norm representatives, nonsquare classification, and exact residue tables — all finite arithmetic verified by kernel computation. Registered as graph node `actual-third-band-odd-quotient-input`. The actual resultant bridge and degree-adaptive witness selection remain unformalized.
