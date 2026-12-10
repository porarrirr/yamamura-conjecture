# Exact conductor-189 lower-divisor collision cut

Refs #1 (scope comment 7574554372), #181/#504/#507/#509/#517.
Mathematical research, exploration. #504 forces a genuine
above-degree odd-valuation prime in the actual conductor-189
factor at n=1750329 and proves the internal cap smooth. #509
excludes this prime through 100,000,000. #517 excludes
conductors 3 and 7 from the possible complementary collision. This cut builds on
those results and does not use their prime scan to bound the gcd. Concurrent
#518 independently found two actual above-degree primes
103418533 and 438521581 where precisely one stationary root
occurs, of order 189, at depth one. Its pinned numerical
certificate was separately replayed. The uniform negative
cut here is a different statement: no prime greater than n
can ever be shared with the listed conductors, not merely
that the two identified primes are unshared. This is not
needed to certify either prime after #518.

Let D=lcm(1,...,n), A=D F_n and
P_d=Res(Phi_d,A)=N_{Q(zeta_d)/Q}(A(zeta_d)).
For p>n the smoothing multiplier D is a unit. Consequently the
support of P_d at such p is that of the actual rational factor R_d.
For a finite set C of conductors, every common p>n between R_189
and some R_d, d in C, divides gcd(P_189,P_d). Conversely if
every such gcd is D-smooth, every member of C is excluded for
all p>n, not just for primes below a search cutoff. Equivalently
gcd(P_189, product_(d in C) P_d) is D-smooth, without building
that large product. Positive factors are nonzero here, verified
by integer replay.

## A single folded harmonic vector and relative cubic norms

Write a_i for the exact coefficient of A modulo X^189−1. For
d|189 the specialization is exactly
```
 A mod (X^d−1) = sum_{j=0}^{d-1} X^j * sum_{i=j mod d} a_i.
```
This follows by congruence of exponents and does not assume
anything analytic about the harmonic coefficients. Only one
harmonic fold is needed for the proper-divisor cut. For
conductors not dividing 189 a separate exact fold is required
and is not inferred from the 189 vector.

When 9|d, set g=d/3 and w=X³ in Q(zeta_d). In Q(w)[X],
the relative norm of a+b X+c X² is
```
 a³+w b³+w² c³−3w abc.
```
It is the determinant of multiplication on 1,X,X²:
the columns are (a,b,c), (w c,a,b), (w b,w c,a).
In the exact cyclotomic step Phi_d(X)=Phi_g(X³) and the
contraction uses a monic division in Z[w]. Repeating the
step shrinks 9→3, 27→9→3, and 63→21. At 21 write
X=η w^5 with η=X^7 of order 3 and w=X³ of order 7; the
quadratic relative norm of a+bη is a²−ab+b². At 7 the
conjugation pairs and the three residual real conjugates
complete the norm by a constant number of integral
multiplications. At 3 the same quadratic expression
finishes the norm. These formulas avoid a very slow
general-purpose integer resultant on multi-megabit
coefficients, while every small test compares against one. For extras divisible
by 49, a seven-fold relative norm uses conjugation by
X↦X^(1+d/7) and contracts coefficient indices divisible by 7.
Indeed Phi_d(X)=Phi_(d/7)(X^7), so the standard power basis
separates the seven residue classes; the computed invariant
really belongs to the subspace at residue zero. The expensive 189
norm, adapted from #504, uses the degree 108→36→18→9→3→1 tower
of #504. Its temporary
integer scaling is divided out exactly, and for the internal
symmetric cap its primes are all ≤n.

Each numerical conductor norm is also checked independently
as a direct modular resultant at three primes. The small
n=189,1323,1701 replays use the full original polynomial for an
independent folding test and direct integer resultants for
all proper divisors and 189. A generator gcd is then stripped
repeatedly by gcd with D until coprime; ending at 1 is an
exact certificate of smoothness, not a probable factoring test.

## Scope of the conclusion

This is a complementary collision exclusion at one actual
degree, not a solution for all odd squares. The cut alone
does not infer an odd total valuation at an arbitrary
odd prime in R_189 until every remaining complement is
checked or proved impossible. The pointwise witnesses
at this degree are now known by #518. The new proof
selection questions for n=26040609 and n=234365481
from #504 are separate.

## Replays

`python3 Yamamura/Research/check_189_proper_divisor_cut.py`
runs the three exact small controls (Python 3.12.16,
python-flint 0.9.0, SymPy 1.14.0). Use `--target` for the
actual n=1750329 cut and `--extras 49 81` to include two
conductors outside the 189-divisor lattice.
Lean verifies the gcd cut, root-of-unity exponent folding,
and the symbolic cubic multiplication determinant; the large values are
computed in Python and are not Lean axioms.

## A cheaper internal two-label cap: no full integer norm needed

In #504's cubic field, use the numerator
Y=a+bη+cη² with η³−21η−28=0. The common denominator of
its coordinates is supported at 2 and 3. Put
```
 L=b²-ac-21c²,       M=ab-28c²,       N=a(a+21c)-28bc.
```
Away from 2,3,7, at a split prime the three roots of the
cubic polynomial are distinct (its discriminant is 126²). Two or more labels vanish
if and only if the prime divides gcd(L,M,N). Indeed if
c is nonzero mod p, the polynomial identity
```
 c²*(X³-21X-28) - (cX-b)*(cX²+bX+a) = L*X+M
```
implies the two-root condition iff L=M=0: a nonzero
quadratic divides that separable cubic exactly in this case.
N then vanishes because c*N = b*M−a*L.
If c=0 mod p, the conditions reduce to b²=a²=0, exactly
when the polynomial is identically zero. The same
argument classifies geometric roots even if the cubic is
not split. This is an exact test for the two-label cap's
prime support, not a claim that the multiplicities are
the same as those of gcd(Norm(Y),e₂(Y)).

Compute g=gcd(L,M) first. For g nonzero, reduce a,b,c
modulo g before forming N: higher-degree norms and
symmetric coefficients of Y are never needed. Use
`--minors-only --degree 1750329` to replay the first degree
or change the degree for the two outstanding controls of
#504. The default tests check 15,425 coefficient triples
against an independent polynomial gcd over five finite
fields; Lean proves the pseudo-remainder identity by ring
normalization. This shortcut attacks the internal cap
only; it does not rule out another conductor sharing the
same rational prime.

## Recorded large-degree result

At n=1750329 the exact (unscaled) P_189 has 272,696,107
bits. The quadratic internal cap has 26 bits before stripping,
and its rough part is 1. This independently reproduces the
internal smoothness from #504 without multiplying the three
cubic conjugates to obtain either e₂(Y) or Norm(Y).

The exact cross-cap replay showed gcd(P_189,P_d)=1 even
before removing small primes for these conductors:

| d | bits of P_d |
|---:|---:|
| 3 | 5,049,927 |
| 7 | 15,149,783 |
| 9 | 15,149,783 |
| 21 | 30,299,569 |
| 27 | 45,449,351 |
| 49 | 106,048,486 |
| 63 | 90,898,703 |
| 81 | 136,348,054 |

That is all proper complementary conductors at most 81,
including the complete set of proper 189 divisors, with
no restriction on the size of the common prime. Longer
complementary cuts are not certified here. The final Lean
module verifies the necessary two-root implication, not
only the underlying symbolic formula. Exact proofs of the
remaining numerical cut for arbitrary degree, and a
pointwise witness for every Q3 square, remain open.

## Lean verification status

`Yamamura.Research.Conductor189ProperDivisorCut` compiles under Lean 4.36 and is kernel-checked: common-prime exclusion through gcd cuts, scaled support invariance, exponent folding, the cubic multiplication determinant identity, the quadratic prem evaluation, and the necessary two-root implication killing the quadratic cut. Registered as graph node `conductor-189-proper-divisor-cut-input`. The large integer cap computation and uniform witness selection remain unformalized.
