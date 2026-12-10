# One more tame digit and a pure-wild parity jump

Refs #1 ([scope 7571524136](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7571524136)), #396/#481/#497/#499/#503. Mathematical research, exploration. No target or route change. This extends the written pointwise threshold in #481 by one normalized digit and gives a separate transition at the tame identity. It is not a uniform prime selector.

## The squareclass statement

Let p be an odd prime, N odd and prime to p, a>=2, n=N p^a, h=floor(log_p N), and e=h+a. Set A=p^e F_n and normalize valuations by v(p)=1. For nonidentity N-th roots xi (in the unramified splitting field), assume v(A(xi))<=h+2. Assume also t=v(A(1))<=h+2. Then
```
 [disc(F_n)]_p =
 [(-1)^(n(n-1)/2) n Res(G_N,A) p^[t=h+2]]_p,
 G_N = (X^N-1)/(X-1).
```
For odd square n the sign and n drop out. Crucially, the
indicator at the exact boundary t=h+2 is an odd **pure-wild**
conductor contribution. All mixed tame/wild conductors are
individually square under the displayed nonidentity depth
condition. Below the boundary all pure-wild conductors are
also squares. Above the boundary the top pure-wild squareclass
is still [p], but this statement does not control every
lower pure-wild conductor.

## Strict nonidentity comparison at each wild level

Take xi != 1 of order dividing N and primitive zeta of order
p^b, 1<=b<=a. Terms of denominator valuation j>=b do not
contribute to A(xi*zeta)-A(xi). For j<b write k=p^j u,
p not dividing u. Group the range u<=N p^(a-j) into
residue classes u=r+p^(a-j)i, 0<=i<N. Within each group
zeta^(p^j u)-1 is constant of valuation
1/(p^(b-j-1)(p-1)), while 1/u=1/r mod p^(a-j).
The constant reciprocal part vanishes because the sum of
xi^(p^a i) over this exact range is zero. Thus each group
has valuation at least
```
 e-j+(a-j)+1/(p^(b-j-1)(p-1)).
```
The smallest bound is at j=b-1: if j<b-1 the integer part
is at least two larger and the fractional part is positive.
Consequently the difference has valuation at least
```
 h+2(a-b)+2+1/(p-1).
```
If v(A(xi))<=h+2(a-b)+2, each ratio A(xi*zeta)/A(xi)
is a principal unit. For any d0>1 dividing N the product
of such ratios over primitive d0 and p^b roots is rational
over Q_p and hence is a square (odd p). The comparator is
a rational tame norm raised to even phi(p^b), also square.
This works even with nonsplit tame roots, since no splitting
over the ground residue field is assumed. Without the extra
shell cancellation this individual threshold is generally
one digit lower at b=a.

## Pure wild transition and its angular unit

For xi=1, the direct termwise bound (without tame geometric
cancellation) gives v(A(zeta)-A(1)) >= e-b+1+1/(p-1).
Thus for b<a and t<=h+2 the pure-wild norm has trivial
squareclass. At b=a it is likewise trivial if t<=h+1.

At b=a and t>=h+2 put lambda=zeta^(p^(a-1))-1.
Only the shell k=p^(a-1)u with p not dividing u can
contribute at valuation h+1+1/(p-1) to the difference;
every shell below this has integer part at least h+2.
Modulo higher valuation,
```
 A(zeta)=p^(h+1) lambda ( -N + higher terms).
```
In the shell, ((1+lambda)^u-1)/u has leading coefficient
1, and the number of terms is N(p-1), reducing to -N.
The norm of lambda from Q_p(zeta) is p^(p^(a-1)).
The norm of the remaining unit has residue (-N)^phi(p^a)
=1 in F_p, since the extension is totally ramified. The
scale p^(h+1) has even norm exponent. Therefore the
pure conductor p^a has precisely local class [p], including
its angular bit. Taking the product over all d|n,d>1 yields
the stated formula; scaling A back to F_n uses the even
exponent n-1.

## Computing the extra tame digit with a short correction

With z=xi^(p^a), y=xi^(p^(a-1)) and
B_N(z)=p^h sum_(k<=N) z^k/k, one has for xi != 1
```
 A(xi) = B_N(z)+p^e
           + p^(h+2) N/(1-z) sum_(r=1..p-1) y^r/r²
              mod p^(h+3).
```
For denominator shell j<a, grouping as above (now omitting
the wild factor) gives valuation at least e+a-2j.
The only relevant shell is j=a-1. Expand
1/(r+pi)=1/r-pi/r² mod p². The constant reciprocal term
vanishes and sum_(i=0..N-1) i z^i=-N/(1-z).
Here 1-z is a unit because xi has order prime to p.
For xi=1 the digit is instead
```
 A(1) = B_N(1)+p^e + [p=3] 2 p^(h+2) mod p^(h+3).
```
In the j=a-1 shell, sum_(r=1..p-1) 1/r²=0 mod p
for p>=5 and pairing r,p-r gives sum 1/r=0 mod p².
For p=3 expand each pair r+3i, r=1,2 mod 9: its sum
is 6-6i, and across i<N it reduces to -3N²=6 mod 9.
The j=a-2 shell is zero at the required precision because
each nonzero residue mod p occurs pN times; lower shells
do not contribute. For every a>=3, y=z^(p^(-1) mod N),
and p^e vanishes at the precision. Thus the extra
test in coordinates z is independent of a, up to a
permutation of the tame roots, for all even a>=4.
The short correction determines every depth through h+2
and its normalized residue, not just whether a root is active.

## Actual boundary control

Take p=11, N=7, a=4, n=102487 in strict Q3. Here h=0 and
H_7=363/140, of 11-adic valuation 2, so t=2. All
nonidentity tame roots have unit A(xi) (the exact gcd of
the reduced tame polynomial with G_7 is 1). All mixed
and lower pure-wild factors are squares. The sole odd
valuation at 11 comes from the actual conductor 11^4.
In the discriminant the extra prefactor has class -7=4 mod
11, a square, hence 11 witnesses the full discriminant.
This control is **not** a square degree. The formula
applies to square N and even a, but no square N control
with a nontrivial pure-wild boundary bit is asserted.
A finite preliminary scan with odd square N<=250000 and
prime p<=97 found no identity boundary candidate; it is
not used as proof and is not part of the maintained replay.

Replay `node Yamamura/Research/check_wild_depth_two.js`.
Hosted V8 PASS: 304 strict nonidentity coefficient-row
checks, 22 independent tame/identity corrections and two
pure-wild leading coefficients, folding the original
harmonic coefficients in the cyclotomic quotients.
Lean 4.36.0 compiles `Yamamura.Research.WildDepthTwo` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.WildDepthTwo` and `Yamamura.Target`; import/axiom audit clean).
First formal goal: reciprocal shell cancellation and the
strict valuation comparison, then the pure-wild norm
bridge. First mathematical goal: determine whether the
identity jump can occur for odd-square cofactors and find
a witness selector for the remaining degrees outside
this ramified criterion. #483 rules out a ramified-only
selector in general.

## Lean verification status

`Yamamura.Research.WildDepthTwo` compiles under Lean 4.36 and is kernel-checked: reciprocal shell cancellation `x⁻¹−y⁻¹ = (y−x)/(xy)`, inverse pairing `j⁻¹+(N−j)⁻¹ = N/(j(N−j))` — the short reciprocal correction kernel, depth strict separation `h+2 < h+2(a−b)+2`, even tower gap parity, and exact `n = 7·11⁴` control dimensions. Registered as graph node `wild-depth-two-input`. Square-cofactor boundary determination and pure-wild norm bridges remain unformalized.
