# Least witness 7 in a fixed ramified square tower

Refs #1 ([scope 7572756632](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7572756632)), #181/#334/#481/#501/#503/#504. Exploration. Credit #181 for the known ramified witness at n=1750329. New delta: certify the **least** witness by excluding 2,3,5, and obtain an exact lower count in the fixed square tower. This is separate from searching for the above-degree conductor-189 prime and does not close that collision problem.

## Uniform band statement

Let n>4 be an odd square in strict Q3 with k>=3, 3|n and 5 not dividing n. Only the two bands m_3=1 and m_7=2 are needed. **No 5-band condition is necessary.**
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

At p=3, m=1 gives K_m=1 and representative 1.
Also, at m=2 its root is 1 and the representative is
n mod 3; hence if 3 does not divide an odd square n,
neither possible 3-band can witness.

At p=5 all four leading bands are neutral on odd squares
prime to 5. Band 1 is immediate. Band 2 has root -2 of
order 4; band 3 has roots -1 and 2 of orders 2 and 4.
As n=1 mod 4, each G-value at those roots is 1. In
band 4, K_4=(X-1)(X²-X+1) over F_5. The linear
factor contributes G(1)=n, a nonzero square. The roots
alpha of the quadratic have exact order 6. If n=1 mod
6 the G-values are 1; if n=3 mod 6 they are
-2/(alpha-1). Since the quadratic evaluated at 1 is 1,
their product in the second case is 4 mod 5. These are
the only odd-square residues mod 6; the full representative
is always a nonzero square.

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
49^u, so m_7=2 for every u. At u=0 the exact windows
are (1572864,1835008) for strict Q3, (1594323,3188646)
for the 3-band.
The multiplicative margins of n_0 inside these
windows are strictly greater than 1+(p-1)/B_p
on both sides for (B_2,B_3)=(21,21).
Since p^(1/B_p)<=1+(p-1)/B_p by concavity, the windows
persist whenever u log_p 49 is within 1/B_p of an
integer in all three coordinates.

Place the H+1 multiples u(log_p 49)_p, 0<=u<=H,
in the product torus grid of 441 cells. Subtract
the earliest index in the most occupied cell from
each index in that cell. There are at least
ceil((H+1)/441) distinct nonnegative differences,
and all satisfy the strict margins simultaneously.
Hence **every finite prefix 0<=u<=H** contains
at least that many actual strict-Q3 square degrees for
which the least witness is 7. No log independence
assumption or inference from sampled density is used.
An independent exact window scan gives 700 such degrees
among 5001 exponents (a sample, not the exact density).

## Verification

`node Yamamura/Research/check_least_ramified_seven.js`:
hosted V8 PASS. Exact modular norm representatives at
n_0 are 1, 1, 3 at 3, 5, 7 respectively; the checker also
cross-checks 96 p=5 and 40 p=3 leading-band representatives.
Four direct
multiplication determinants check the Q3 mod-8 formula
by folding the original coefficients (n=25,49,51,99).
All grid margins and the 5001 samples are exact.
Lean/cache/tests/full verifier NOT RUN.
First formal goal: resultant reduction with no
separability assumption and the complete mod-8 product
expansion. This is not a universal witness selector,
and it does not identify the guaranteed larger 189 mark
for n=1750329.
