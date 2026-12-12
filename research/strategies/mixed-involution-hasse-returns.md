# An actual mixed Frobenius orbit realizes both old Hasse signs

Scope #1 comment 7649428556. Builds on #693, #695, #698,
#754 and especially the actual valuation/angle computations of
#756. No target, result, route, graph or verifier edits.

## Character of a mixed involution

Let p be an odd tame prime, and y a nonidentity critical
residue root of odd order in K=F_(p^(2u)). Let τ be Frobenius
to the u-th power, with fixed field F. In the cyclic
odd-order group of y and τ(y), take a to be the unique square
root of y τ(y), and b=y/a. Then a∈F, τ(b)=b^−1, and a
has odd order. Thus

    Norm_(K/F)(1−y) = (1−ab)(1−a/b)
                     = a[(a+a^−1)−(b+b^−1)].

It follows that the quadratic character of 1−y over K is
the character over F of the difference of the two traces.
This extends the pure inversion formula to a genuinely
mixed involution; if τ only fixes y or only inverts y it
specializes to the corresponding unmixed cases.

For the two critical trace weights A and (1−y)A, the ratio of
Hasse signs under an even full valuation at a tame prime is
the product of chi_K(1−y)^d over residue orbits of depth d.
To see this, a formerly unit unramified rank-f trace block of
weight c becomes p^d times that unit form. Its individual
Hasse change under the unit twist is chi_K(1−y)^(d(f−1)).
The determinant change is the same unramified norm unit
character; crossing other blocks contributes the power
V−fd, with V the original total determinant valuation.
Unit-unit symbols are + at odd p, so several twists combine
without extra terms. This gives exponent V−d, hence d mod
two if V is even. The ratio does not by itself decide the
individual Hasse signs or the local determinant unit.

## Actual nonsplit examples at p=59

Take n0=15532131605² and p=59. The complete critical gcd is
g=X²+20X+17, with roots of order 145; 59 acts as inversion
at 5 and as identity at 29. Put a=y^30 and b=y^116. Then
a=28, a+a^−1=47, and b+b^−1=33 in F_59. Their difference 14
is a nonresidue; directly Norm(1−y)=38 is also a nonresidue.

The existing #756 two-digit harmonic replay gives normalized
depth-one digit 42+15y with norm 10, a nonresidue. There is
exactly one degree-two contact and all remaining blocks are
units. The Hasse sign of its rank-two depth-one trace is
chi_p(−1) chi_p(disc(g)) chi_p(Norm(42+15y))
=chi_p(Norm(42+15y)) at p=59, since both of the first
characters are −1. Cross terms with the unit remainder
are trivial because the singular determinant has valuation
two. This gives **(−1,+1)** for the two full local forms,
while the actual full normalized determinant unit is 46, a
residue, and valuation two in the cleared critical product. The unscaled rational discriminant has even valuation 2−a(n−1) at this tame prime when 59^a is the maximal 59-power at most n. Common LCM normalization does
not change the signs: it scales the singular rank-two trace
by a unit, and all regular forms stay unit forms.
In contrast the first #756 degree 1305² gives (+1,−1) and
full nonsquare unit 6, despite the same mixed involution
and the same depth pattern.

This also produces a new concrete matching degree
n1=18106931211636976747824965246223957254907653617595025,
a strict-Q3 odd square. It has the same complete **local**
grid at 59, full square unit 46 and signs (−1,+1).

## An infinite actual family preserving the match and an outside obstruction

Use R=8663459792406981, M=227985784010710 and n_t=n0 R^(2t).
The replay checks R≡1 mod M and gcd(R n0,59·47)=1.
With H=H_8, the nonzero-root factor of H(X−1)g is
(H/X)(X−1)g and X^M=1 in its quotient over F_59. Thus
X^n modulo H(X−1)g is unchanged through the progression:
its remainder on the factor X is zero and on the nonzero
factor follows from the period. This preserves the entire
mod-59 critical gcd, and preserves G0 modulo H by
division of the remainder by the monic (X−1)g.
Here G0=(X^n−1)/((X−1)g). The regular resultant's leading
coefficient multiplier is also unchanged, since 58|M.

Require strict Q3, and let a=floor(log_59 n_t). Require a
odd and floor(n_t/59^(a−1))=472. The normalization 59^a
makes the coefficients modulo 59² depend only on these
472 reindexed terms; the constant vanishes. The singular
lift has order 145 and 59²≡1 mod 145, so a odd preserves the
Teichmüller input and the divided digit. Regular and singular
parts therefore remain unchanged. The seed n0 has a=11
and these two leading digits; n1=n0 R² has a=29.

At 47 require leading digit 2. Its normalized stationary
unit character is that of (2^n+1)/3, since
H_2=X(X+2)/2 and the critical degree is even. Because 46|M
this residue remains 33, a nonresidue at 47. Thus a
different prime always certifies actual full nonsquareness.
This independent witness is not necessarily an odd valuation
and is not claimed to be a collision prime.

The three conditions are open near n0 on the torus with
coordinates log_2 n mod 1, (log_59 n)/2 mod 1, and
log_47 n mod 1. The orbit of n_t is a translate of a fixed
cyclic torus sequence. Pigeonhole differences give arbitrarily
small positive returns, either with unbounded times or by
an exact period. The closure of the nonnegative multiples
of the torus increment is therefore a compact subgroup
(the negatives are limits of positive translates). Given a
smaller open neighborhood U of its initial point, the negative
translates of U by nonnegative times cover this compact subgroup,
since the positive orbit is dense there. A finite subcover
gives a fixed bound B between visits to U. No independence
of logarithms is needed.

In fact the multipliers k≡1 mod M with the same three
conditions on n=n0 k² have **positive lower relative natural
density in that reduced class**. Choose U with compact closure
inside the original open box. Around each good R^t, varying k
in [R^t exp(−δ),R^t exp(δ)] for a fixed small δ>0 keeps the
three conditions in that box, since their logarithmic
coordinates depend linearly on log k. Among k≡1 mod M the
arithmetic data are unchanged. For every large X a good
geometric center R^t can be chosen within a fixed logarithmic
distance below X and far enough below that its entire interval
is contained in [1,X], by the bounded gap B. Its interval
has length at least c X for a constant c>0, hence contains
at least c X/M−1 members of the class. These actual
constant-one strict-Q3 odd-square degrees all have the
*same single-prime complete nonsplit local pattern*: full
square and both required old signs at 59, but the separate
angular witness at 47.

The argument does not determine which other collision primes
exist, nor assert that the conditions hold across the whole
global collision support. In particular it does not refute
Yamamura. A proof relying on these two signs cannot discard
nonsplit mixed-involution collision sites one at a time.

## Replay

    python3 Yamamura/Research/check_mixed_involution_hasse.py
    python3 scripts/verify.py

The Python replay checks the period, both geometric remainders,
lifts, determinant angles and exact two-dimensional Gram signs
at all three actual degrees; the third actual degree and
the infinite recurrence are new. Lean checks the trace-difference
identity, the explicit return bounds, primes and residue markers.
The full harmonic linkage, Hasse factorization and torus
recurrence are written arguments.
