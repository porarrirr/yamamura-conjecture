# An exact above-degree cross-conductor cap without factoring either norm

Refs #1 ([scope 7574223327](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7574223327)), #181/#504/#507/#509. Mathematical research, exploration. This removes one actual complement from the #504 obstruction at the hard odd-square degree; it does not remove every complement.

## Result

At actual strict-Q3 n=1750329, **no rational prime p>n
can divide both R_3 and R_189**. Thus #504's forced
above-degree conductor-189 odd valuation at this degree
cannot be canceled by conductor 3, irrespective of that
prime's angular unit or deeper valuation. The separate exact route below also excludes conductor 7. The other 31 complementary conductors are not ruled out by these pairwise gcds.
This is not the first non-square certificate for
this degree; #181 already uses the different prime 7.

Two exact controls check the entire complementary
above-degree cap of R_189 at n=189 and n=1701. The latter
is strict Q3 and has the explicit marked p=69931 of
#507, but is **not** an odd-square degree. At both
degrees there is no common above-degree prime with
any other actual conductor, not merely with d=3.

## Exact test and large-instance computation

Put D=lcm(1,...,n), A=D F_n, and R_d=Res(Phi_d,A).
For an integer R not zero, strip its primes <=n by
dividing it repeatedly by gcd(R,D); use the current
positive quotient in the next gcd. This terminates,
gives the exact original valuation at every p>n,
and requires no factorization of R. In particular if
M is the resulting rough part of R_3, then
```
 gcd(M, R_189 mod M)
```
is exactly the rough part of gcd(R_3,R_189), retaining
multiplicities. The modular norm through the monic
cyclotomic quotient is valid even if M is composite
or has prime powers. There is no division by a
coefficient in the main norm calculation.

Form A folded into the 189 residue classes by rational
product trees. When a progression pair is (Q,P),
it stores sum 1/k=Q/P without assuming the pair is
reduced; the balanced merge is
(Q1*P2+Q2*P1, P1*P2).
Reduce each pair by its integer gcd. Its denominator
divides D, giving the exact integer folded coefficients.
A second fold mod 3 yields a+bX+cX², so
```
 R_3=(a-c)^2-(a-c)(b-c)+(b-c)^2.
```

Rather than form R_189 as an integer, use the following
tower in the unknown-modulus ring. For both
189 -> 63 and 63 -> 21, Phi_(3d)(X)=Phi_d(X³).
With W=X³, the relative norm of a+bX+cX² is
```
 a³+W b³+W² c³−3Wabc.
```
Finish in the degree-12 ring at conductor 21 via the
CRT generators 8 (order 2) and 10 (order 6), using
successive quotient norms by 8, 10³ and 10. All
identities are integral polynomial operations.
The packed modular convolution works in bounded
blocks: the digit width is at least 2*bitlength(M)
+ceil(log2(degree))+1, so no within-block carry
is possible before unpacking. Summing overlapping
convolutions gives the exact modular product.

At n=1750329 the independently reported values were:
```
 bitlength(D)                         2524964
 bitlength(R_3)                       5049927
 bitlength(rough R_3)                 5049913
 nontrivial gcd strips               1
 bitlength(R_189 mod rough R_3)       5049912
 gcd(rough R_3, R_189 mod rough R_3) 1
```
The initial hosted V8 run took 768 s total (about
32 s to clear A, and 501 s through the modular norm).
This run never constructed the roughly 273-million-bit
R_189 of the separate #504 computation. Timings are
hardware-sensitive; the CLI marks this as an optional
heavy check.

## Independent exact integer tower and subsequent prime-pool test

The optional exact route uses signed carry-free blocked
convolutions for the cubic steps instead of reducing
modulo the rough modulus. In degree 12 write W=zeta_21
as J*T^5, where J=W^7 (order 3) and T=W^3 (order 7).
The norm of a+bJ over the T-field is a²−ab+b².
Then with theta=T+T^-1 and theta³+theta²−2theta−1=0,
write u+vT over the real cubic field; its norm is
u²+theta*u*v+v². A last size-3 exact determinant
finishes the integer R_189. This keeps the high-width
coefficients out of larger multiplication matrices.
The modular and exact routes agree in independent
small cases. The large exact route independently repeats
rough gcd 1 for conductor 3 and gives a 15149763-bit
rough modulus for conductor 7, also with gcd 1 (684 s
through the two checks in the initial run). For n=1750329 the exact route obtained
the **272696107-bit R_189** in 226 s before the cross
gcds, consistent with #504's independently scaled
bitlength. The literal second route does construct
R_189; the primary modular route does not.

Once exact R_189 is available, a pool of known primes
is screened using a single gcd with their product,
then segment products and individual candidate primes
to recover any hits. The optional search restricts to
p>n and p in {1,4,16} mod 63, as in #504. This avoids
recomputing an algebraic norm per prime batch. For
survivors it reports the exact norm valuation, the bounded
complete binomial mask when the base-root degree permits,
and the
dyadic probe's beta mark when constant over the active
factor. The active polynomial is gcd(Phi_189,A mod p);
the beta character is evaluated in its finite algebra,
without lifting a root. Controls recover exactly p=379
at degree 189 and p=69931 at degree 1701 in their
specified bounded pools, both with verified beta sign -1.
A nonconstant sign is reported as such, not resolved
by the test. The mere existence of a hit would not
by itself exclude external cancellation.

## Smaller controls and verification

* At n=189 all six other conductors (3,7,9,21,27,63)
  give rough gcd 1. The small integer norms use exact
  Bareiss determinants in their monic quotients.
* At n=1701 the complete actual R_189 has 266791 bits
  and is already prime to D. This is small enough to
  reverse the orientation: compute each of the ten
  complementary norms modulo this one rough R_189.
  The same cubic identity recursively removes higher
  3-powers down to base conductors 3,7,21. All ten
  gcds were 1. Initial exact V8 run: 194 s.
* The n=189 and n=1701 d=3 residues also agree with
  an independent Euclidean resultant over the actual
  composite rough moduli (all its pivots were units).
  Extra prime-resultant checks, exact block-split vs
  full packing checks, and 1000 independent gcd
  comparisons pass. A labeled **synthetic** polynomial
  with roots of orders 3 and 189 in characteristic 379
  yields nonempty rough cap 379, so the test is not
  merely a unit-only check.

The accelerated gcd uses short blocks of approximate
high bits only to propose a unimodular transform.
The transform is applied to the exact integers
and accepted only if both nonnegative reordered
arguments strictly shrink; a fallback full remainder
is always available. Thus approximate quotient
choice cannot change the final gcd.

Replay:
```
 node Yamamura/Research/check_conductor_189_rough_cross_cap.js
 node Yamamura/Research/check_conductor_189_rough_cross_cap.js --full-1701
 node Yamamura/Research/check_conductor_189_rough_cross_cap.js --target
 node Yamamura/Research/check_conductor_189_rough_cross_cap.js --exact-target
 node Yamamura/Research/check_conductor_189_rough_cross_cap.js --exact-scan LOW HIGH
```
Hosted V8 PASS. Lean 4.36.0 compiles `Yamamura.Research.CrossCapLowConductors` with no `sorry`: kernel-checked strict-Q3 anchor factorization, cross-cap bit-length dimensions, small-anchor divisibility, and exact replay dimensions. Cyclic norm arithmetic, exact rough-gcd equivalence, the huge integer norm computation, and the discriminant bridge remain unformalized. PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.CrossCapLowConductors` and `Yamamura.Target`; import/axiom audit clean). First formal goal: the cyclic modular
norm and exact rough-gcd equivalence. The exact search was carried out through 500M and gave
two marked primes; see [#518](https://github.com/porarrirr/yamamura-conjecture/pull/518)
for the independently verified p² evaluations and complete
masks. Pairwise gcd exclusions and one successful degree
are not a pointwise witness selection theorem.

## Lean verification status

`Yamamura.Research.Conductor189RoughCrossCap` compiles under Lean 4.36 and is kernel-checked: rough-gcd exclusion (`gcd = 1` strips all common divisors), the prime collision exclusion — no prime divides both resultants once the pairwise gcd is `1`, the cyclic geometric norm factorization `(x−1)·Σx^i = x^n−1` as the norm-telescope core, coprimality inheritance, and exact control arithmetic (`1750329 = 1323²`, conductor splitting). Registered as graph node `conductor-189-rough-cross-cap-input`. The resultant norm computation, rough modulus tower, and cap bounds remain unformalized.
