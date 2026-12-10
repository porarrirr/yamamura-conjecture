# Batched conductor-189 norms without factoring candidate moduli

Refs #1 ([scope 7572634591](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7572634591)), #181/#504/#507. Mathematical research, exploration. This is a practical exact arithmetic route for locating the marked prime of #504, not a new Hilbert or guaranteed noncancellation theorem.

## Exact modular norm without a huge integer norm

For n a multiple of 189, group the actual reciprocal sums by residue
class r modulo 189. Use the same balanced pairs (Q_r,P_r) as #507:
P_r is the product of the indices k in that class, and
Q_r=P_r sum 1/k. Their join is
(Q_1 P_2+Q_2 P_1,P_1 P_2). For any modulus M supported on primes
p>n, all P_r are invertible modulo M, including M containing prime
powers. One inverse of the product, followed by back substitution
of its prefixes, evaluates the polynomial A=F_n(zeta_189) in
(Z/M)[X]/Phi_189. Because the actual L_n is also a unit here,
the support of this norm is the support of R_189, and the
normalization scalar L_n^108 is a square.

In (Z/189)^× take g=29 (generator 2 mod 27, identity mod 7)
and h=136 (identity mod 27, generator 3 mod 7). The group is
C18×C6. Write sigma_u for substitution X -> X^u. Successively
take these five cyclic quotient norms:
```
 (g^9,2), (g^3,3), (g,3), (h^3,2), (h,3).
```
A pair (u,k) is the multiplication of sigma_u^i of the incoming
element for i=0,...,k-1. The successive products run through all
108 automorphisms exactly once: the exponents for g are
9i+3j+k with i in [0,1], j,k in [0,2], and those for h are
3i+j with i in [0,1], j in [0,2]. Product and reduction are
integral operations, so this computes the actual scalar norm
modulo arbitrary composite M (even when the cyclotomic algebra
over its residue ring is not a field).

In each multiplication represent coefficients in [0,M), pack
in base 2^w with w=2 bitlength(M)+8, multiply as integers, and
unpack before reducing by Phi_189. Each ordinary convolution
coefficient is at most 108(M-1)^2<2^w, hence there is no digit
carry. This arithmetic needs eight polynomial products for
the whole norm. It is a modular quotient computation, not
an evaluation of the enormous rational conductor norm.
At a product M of distinct candidate primes, gcd(norm,M)
is exactly the product of station primes in that batch. For
M with prime powers it gives the capped norm valuation at
each prime; taking one extra digit also retains its unit.
This can be used on a separately computed complementary
norm modulus stripped of primes <=n, without factoring it,
if that modulus can be constructed. No such global
complementary modulus is evaluated here.

## Independent CRT Euclidean check, including nonunit pivots

For squarefree M whose factors are the trial primes, one may
instead compute the polynomial gcd with Phi_189 over the
residue factors simultaneously. If the nonzero leading
coefficient c of a divisor is not a unit, split M into
g=gcd(c,M) and M/g, reduce both polys in each branch and
continue separately. These factors are coprime, and in the
g branch specialization can change the degree. Every
accepted leaf has positive gcd degree over each prime in
its modulus; a constant unit divisor rejects the whole
branch. Induction on the splits and Euclidean remainders
proves equality with the support computed by the norm gcd.
A nonunit pivot alone is **not** a station: X²+1 and
5X+1 modulo 35 give a split and no station in either branch.
The cyclic norm algorithm also works modulo prime powers;
this particular Euclidean splitting argument is only stated
for squarefree moduli.

## Smaller-ring norm and a second batching layer

The alternative implementation first takes the relative
cubic norm down 189 -> 63 -> 21. In both steps
Phi_(3d)(X)=Phi_d(X³), so the incoming polynomial is
a+bX+cX² in the basis over Y=X³. Multiplication over the
three cubic conjugates gives
a³+Y b³+Y² c³−3Yabc. Finish in the degree-12 ring at
conductor 21 by three small cyclic quotients of degrees
2,2,3. This agrees with the full degree-108 chain in
nine further exact residue/prime-power controls.

The manageable-size CRT batch moduli are themselves
leaves of a remainder tree. For each folded numerator
and denominator, reduce it once down this tree instead
of independently reducing the long integer at every
leaf. Prefix inverses and norm evaluation then operate
only on the short leaf moduli. This keeps the 2.5-million
search segments independent. The implementation supports
the original full chain, the compressed chain, and the
independent CRT Euclidean control.

## Exact controls and hard-degree scan

* At n=1701, p=69931 the actual norm of F_n(zeta_189)
  has valuation one, and its normalized unit is
  2354972018 modulo p² (the unit here is the product over
  the whole conductor, not the one stationary value).
  Similarly at n=189,p=379 it is 122555 modulo p².
  Both are checked against direct products over all
  108 primitive Teichmuller lifts, independently of the
  composite norm chain.
* Eight further prime components of one composite-modulus
  norm agree with a separate Euclidean resultant using
  direct harmonic coefficients. Both batch algorithms
  find exactly p=69931 in the 8-prime control.
* The known p=7001317 of #181 at n=1750329 has normalized
  conductor-189 unit 5017514 mod p and is **not** a
  conductor-189 station. Its known actual collision at
  conductors 83349 and n does not resolve the #504 mark.

For actual hard n=1,750,329 the search retested the 64,394
eligible primes in 5,000,000<p<=17,500,000 with both the
cyclic-norm and CRT Euclidean algorithms. In five consecutive
segments of width 2,500,000 the exact counts are 13,291,
13,090, 12,831, 12,644 and 12,538; neither method found a
station. Primality comes from a segmented sieve (all base
primes through the integer square root of the endpoint).
Together with #507's 17,986 smaller trials, this excludes all
82,380 eligible primes from n to 17,500,000. The actual mark
guaranteed by #504 is therefore larger, not ruled out.

**Extended exact screen:** 85,412 further candidates in
(17.5M,35M] were checked with the full cyclic norm; 140,950
in (35M,65M] and 160,163 in (65M,100M] with the smaller
rings and batch remainder tree. No station in any segment.
Combined with #507 and the two-method overlap, this excludes
all **468,905** eligible primes in n<p<=100,000,000.
The marked prime guaranteed by #504 is larger; existence is
from the reciprocity argument, not from the finite sieve.
The product method took about 22 s per segment in the
parallel hosted scan; the CRT check about 33–35 s.

Replay `node Yamamura/Research/check_189_batched_norm_sieve.js`.
The baseline scan is optional (`--wide`), the rest is
`--extended`, with independent
small controls and segment-specific `--range LOW HIGH [--crt]`.
Lean 4.36.0 compiles `Yamamura.Research.CyclicNormTowerSieve` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.CyclicNormTowerSieve` and `Yamamura.Target`; import/axiom audit clean).
First formal goal: establish the exact cyclic norm chain
and no-carry bound, then modular resultants.
First mathematical goal: find the guaranteed larger prime
or avoid isolating it via a rigorous upper bound for the
actual complementary collision cap. The exhaustive search
over a finite interval is not a separator at all primes.

## Lean verification status

`Yamamura.Research.CyclicNormTowerSieve` compiles under Lean 4.36 and is kernel-checked: norm tower telescoping over the conjugate tree — the `189 → 63 → 21` layer factorization, CRT coprimality split/join for nonunit pivots, unit screen invisibility at conductor 189, and exact sieve dimensions. Registered as graph node `cyclic-norm-tower-sieve-input`. Finding the marked prime or the complementary collision cap remains unformalized.
