# Least witness 7 in a fixed ramified square tower

Refs #1 ([scope 7572756632](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7572756632)), #58/#181/#334/#481/#501/#503/#504. Exploration. Credit #181 for the known ramified witness at n=1750329. New delta: certify the **least** witness by independently replaying #58's 3/5-adic exclusion and the full dyadic expansion, and obtain an exact lower count in the fixed square tower. This is separate from searching for the above-degree conductor-189 prime and does not close that collision problem.

## Uniform band statement

Let n>4 be an odd square in strict Q3 with k>=3 and 3|n. Only the band m_7=2 is needed. There is no 3- or 5-band condition.
Then p=7 is the least prime at which the actual discriminant is a nonsquare.

For an odd p put e=floor(log_p n), G=(X^n-1)/(X-1), and
K_m(X)=m sum_(j=1..m) X^(j-1)/j. Direct reduction gives
p^e F_n = (X K_m/m)^(p^e) mod p. Provided it is nonzero,
the resulting normalized squareclass is represented by
Res(K_m,G) mod p. Indeed Res(G,X)=1, Frobenius fixes the
base residue, the resultant scalar m occurs to degree n-1
even, and swapping the two arguments has even sign. The
determinant/resultant identity remains valid if p|n:
separability is not used. The discriminant prefactor
(-1)^(n(n-1)/2) n and scaling by p^{e(n-1)} are squares.

For p=3 or p=5 use the d-part of n=d p^a (p not
dividing d). Match the tame nonidentity roots with all
their wild lifts; in the normalized leading residue the
latter have reduction 1 and the former run over all
nonidentity d-th roots. For m_3=1 the tame representative
is 1; for m_3=2 it is G_d(1)=d mod 3. For p=5, bands
1, 2 and 3 give a square because the roots of K_m have
order dividing 4 and d=1 mod 4. In band 4,
K_4=(X-1)(X²-X+1) over F_5. The linear root contributes
d, and the two order-6 roots contribute a product of 1
or 4 as d=1 or 3 mod 6, respectively. Thus the entire
nonidentity tame comparison is a nonzero square, and
it stays so when raised to the odd wild multiplicity p^a.

For the pure wild part, an independent exact finite
harmonic-tree check recovers #58's positive valuation
sets J_3={2,7,22}, J_5={4,20,24}. To justify termination,
H_(p m+r)=H_m/p+ a p-integral term; if v_p(H_m)<=0,
all child valuations are v_p(H_m)-1<0. Thus starting
from 1,...,p-1, only positive nodes ever need children.
The checker visits 11 and 19 actual nodes and uses
exact rational sums. No odd square d is positive, so
for a>=1 v_p(F_n(1))=v_p(H_n)<=-a. At a primitive
p^b-th root xi with b<=a, the terms in
F_n(xi)-F_n(1) vanish when v_p(k)>=b; all others have
valuation strictly greater than -(b-1). Therefore
F_n(xi)/F_n(1) is a principal unit. Multiplying over
all p^a-1 nonidentity pure-wild roots, the comparator
exponent is even and the rational principal unit is a
square at odd p. This proves the full 3/5-adic neutrality
for odd squares, not just the prime-to-p case.

At p=7, K_2=X+2, and -2 has order 6. As 3|n and n is odd,
its value in G is 2/3=3 mod 7, a nonresidue. This remains
valid when 7 is ramified in the degree. All displayed
nonzero leading residues render higher digits irrelevant.

## Dyadic check at the full norm, including 3|n

Put H=2^(k-2). For strict Q3, 2^k F_n(X) mod 8 equals
P(X^H) where
```
 P=4X+2X²+4X³+X^4+4X^5+6X^6
  =X^4(1+2C+4D),
 C=X^-2+3X^2,  D=X^-3+X^-1+X.
```
The H-th power permutes the nonidentity n-th roots, and
the monomial norm is 1. In the product over those roots,
the remaining expression mod 8 is
1+2Tr C+4Tr D+4e_2(C). For 1<=j<=4 all full traces of
X^j (and X^-j) on the nonidentity roots are -1, giving
Tr C=-4 and Tr D=-3. Modulo 2, C agrees on inverse
pairs; cross-pair terms in e_2 cancel, and the
within-pair terms sum to Tr(X^4)=-1 modulo 2.
Thus the normalized full norm is 1 mod 8. This is a
full-product calculation; it does not assume the
individual conductor norms are dyadic squares when 3|n.

## Exact positive-lower-density subset of the fixed tower

Use n_u=3^6*7^(4+2u), u>=0. Its entire 7-scale moves by
49^u, so m_7=2 for every u; also 3 divides every n_u.
Consequently every strict-Q3 member of this fixed tower
has least witness 7. At u=0 the exact strict-Q3 window
is (L,U)=(1572864,1835008). The exact tests
2 L^15<n_0^15 and 2 n_0^15<U^15 give both margins, so
the window persists whenever u log_2 49 is within 1/15
of an integer. Place the H+1 torus multiples of log_2 49
in 15 equal half-open cells. Subtract the earliest index
in the most occupied cell from each index in it. This
gives at least ceil((H+1)/15) distinct nonnegative
differences satisfying the strict margins.

Hence **every finite prefix 0<=u<=H** contains at least
that many actual strict-Q3 square degrees whose least
witness is 7. Exact scan: 1114 of the first 5001 exponents.
The rotation is irrational (no positive power of 49 is
a power of 2), so standard irrational-rotation
equidistribution also gives the limiting fraction
log_2(7/6) of strict-Q3 exponents, all with least witness 7.
The finite lower bound does not rely on equidistribution.

## Verification

`node Yamamura/Research/check_least_ramified_seven.js`:
hosted V8 PASS. Exact modular norm representatives at
n_0 are 1, 1, 3 at 3, 5, 7 respectively; the checker also
cross-checks 96 p=5 and 40 p=3 leading-band representatives,
and verifies the two complete harmonic trees in 30 cells.
Four direct
multiplication determinants check the Q3 mod-8 formula
by folding the original coefficients (n=25,49,51,99).
All grid margins and the 5001 samples are exact.
Lean 4.36.0 compiles `Yamamura.Research.RamifiedLeastSeven` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.RamifiedLeastSeven` and `Yamamura.Target`; import/axiom audit clean).
First formal goal: resultant reduction with no
separability assumption and the complete mod-8 product
expansion. This is not a universal witness selector,
and it does not identify the guaranteed larger 189 mark
for n=1750329.

## Lean verification status

`Yamamura.Research.RamifiedLeastSeven` compiles under Lean 4.36 and is kernel-checked: factorwise norm bridge through ramified reductions, ramified degeneracy isolation, exponent grid transport for the periodic Q3 phase pattern, and exact `T = 15` box density dimensions. Registered as graph node `ramified-least-seven-input`. The resultant bridge valuation analysis, above-degree mark, and universal selector remain unformalized.
