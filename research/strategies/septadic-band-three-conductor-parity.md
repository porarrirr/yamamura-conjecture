# Conductorwise septadic squareclasses in all six leading bands

Refs #1 ([scope 7573418705](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7573418705)), #13/#510/#512. Mathematical research, exploration. #13 gives the total 7-adic bit; this note gives each actual factor in bands 3 and 5, proves sharp support restrictions, and combines these with exact formulas for the other four bands.

## Exact factorwise theorem

Let n be odd, 3*7^e<=n<4*7^e, with e=floor(log_7 n),
and d>1 divide n. The actual rational conductor norm R_d at
p=7 is a unit, and its Legendre sign is (-1)^B(d), where
```
 B(d) = sum_(k|d) mu(k) f(d/k) mod 2.
```
For an odd integer t use the unique coordinates
t=(-1)^x 5^(y+2z) mod 16 with x,y,z in {0,1}; if 3 does
not divide t, let t=(-1)^w mod 3. Then
```
 f(t) = x+y+xy+z+yz+yw       if 3 does not divide t,
 f(t) = 1+x+z               if 3 divides t
```
in F_2. This includes 7 dividing d (or n).

The actual leading reduction gives, up to a unit square,
Res(Phi_d,K_3), with K_3=X²-2X+3. The monomial norm and
the rational scalar to the even degree phi(d) do not
change the bit; swapping arguments also introduces no
sign. The statement uses a resultant identity even for
the inseparable reductions when 7 divides d. If alpha
is a root of K_3 in F_49, its exact order is 48, so
none of the odd exponent factors alpha^t-1 vanishes.
Möbius evaluation of Phi_d(alpha) now gives the formula
with f(t)=chi_bit(N_(F_49/F_7)(alpha^t-1)).
For the finite ANF computation the norm is
3^t-S_t+1 mod 7 with S_0=S_1=2 and
S_(t+2)=2 S_(t+1)-3 S_t. All 24 odd residues mod 48
are checked independently against field multiplication.

## Consequences for the number of conductor primes

Let s=v_3(d) and let l be the number of distinct
prime divisors of d other than 3. Then:

- If s=0 or 1 and l>=4, B(d)=0. If s=0 or 1
  and l=3, B(d)=1 exactly when **all three**
  other primes lie in {3,5} mod 8.
- If s>=2 and l>=2, B(d)=0. If s>=2 and l=1,
  B(d)=1 exactly when the other prime lies in {3,5}
  mod 8, regardless of its positive exponent.
- For pure d=3^s with s>=2, B(d)=1 exactly for even s;
  for d=3 it is also 1.
- Other values are given by the explicit Möbius formula.

Proof: a prime q unlike 3 acts on the coordinates by
translation by its inverse modulo 48 (or modulo 16 when
the argument is a multiple of 3). The translation has form
(x,y,z,w) -> (x+a,y+b,z+c+b*y,w+d). Its difference with
the identity lowers weighted degree by at least 1 when
x,y,w have weight 1 and z has weight 2. For arguments
prime to 3, the unique weighted degree-3 term is yz;
a first difference has leading term b*z, a second has
leading term b*b'*y, and a third is b*b'*b''. The bit
b is 1 exactly for q=3,5 mod 8, including after inversion.
Four differences kill the whole formula. For arguments
divisible by 3 the degree is only 2. If s=1 the 3
difference compares one formula in each sector, giving
the stated bound by l. If s>=2 it stays within the latter
sector and lowers degree once more; the translation by
3^-1 has b=1. With one other prime the result is b_q.
For d=3^s substitute the four powers of 3 mod 16 to
obtain the displayed parity.

Thus arbitrary distinct-prime support is impossible in
this band: at most three prime factors off 3, and at
most one off 3 if 9 divides the conductor. This does
**not** eliminate cancellation among different surviving
factors and is not a p>n cap.

## Fifth-band extension: a sharp high-5 conductor cut

In leading band 5 replace K_3 by
K_5=X^4+3X³−3X²−X−2. In its monic quotient over F_7,
X^2400=1. The exact table computes f_5(t) as the
Legendre bit of the multiplication determinant of
X^t−1; it is nonzero for all 1200 odd residues t
mod 2400. Thus each actual odd conductor unit bit is
sum_(k|d) mu(k) f_5(d/k), with no split assumption,
also when 7 divides d. This constructs the factorwise
table independently of #13's aggregate square-degree
residue table.

Take a=[3|t], b=min(v_5(t),2). Use the unique
(-1)^x 5^j mod 32 with j=j0+2j1+4j2. If a=0 include
the sign bit mod 3. If b=0 write t=2^i mod 25 and
take the two binary bits of i mod 4, with i mod 5
held fixed as one of five slices. If b=1 instead take
the two bits of log_2(t/5) mod 5; if b=2 there are
no 5-coordinate bits. The exact 14-slice ANF gives
these maxima for weighted degree (maximum over the
five slices in columns b=0):
```
          b=0  b=1  b=2
 a=0       8    7    3
 a=1       7    7    2
```
Binary carry weights in j are 1,2,4, in the 4-cycle
they are 1,2, and the sign weights are 1. Translating
a coordinate by a group element preserves the
filtration, and its difference drops one weighted
degree (each changed bit is a lower-weight carry).
Consequently eight or more distinct primes off 3,5
force square when 25 divides d. Without that condition,
nine or more such primes q with q^4=1 mod 25 force
square: these primes preserve the extra i mod 5 slice.

There is a much sharper pattern when 125 divides d.
All squarefree-divisor arguments t retain b=2.
The unique highest-weight term is j0*j1 when a=0,
and j1 when a=1. The 5-difference has low shift bit 1.
Thus:
- If v_3(d)<=1, three or more distinct primes off
  3,5 force square. With exactly two, the bit is 1
  iff both primes are 3 or 5 mod 8. An exponent-one
  3-difference compares the slices, and the a=1
  slice vanishes after three differences.
- If v_3(d)>=2, the additional 3-difference also
  has low shift bit 1. The bit is exactly 1 when
  there are no primes off 3,5 and otherwise 0.

For these highest terms the highest part of the
difference of j0*j1 is b*j1 (b is the low shift bit);
the next difference has highest part b*b'*j0, and
then b*b'*b''. The analogous two differences of j1
give b*b'. The bit of an inverse shift equals that of
the corresponding prime, which is odd exactly in the
announced mod-8 classes.

Actual strict-Q3 square controls at band 5:
n=14325²=205205625 at d=1125=3²*5³, and
n=1848275²=3416120475625 at d=17875=5³*11*13,
both have bit 1. No conclusion about their full
all-conductor cancellations is needed here.

## Synthesis: all six bands for odd squares

Band 1 is factorwise square by monomial reduction.
Bands 2 and 4 have only conductor 3 when present,
by #512's exact Möbius check. Bands 3 and 5 use the
explicit formulas above. In band 6,
K_6=(X-1)(X+2)^2(X-3)^2. For conductors not pure
7-powers no factor on this right side vanishes on
Phi_d, even when 7 divides d (the prime-to-7 order
is not 1). The two squared factors are harmless.
Therefore such a conductor has unit class
[Phi_d(1)]: it is nontrivial precisely for
d=q^j, q≠7, with q a nonresidue mod 7. Here
Phi_d(1)=q for prime powers and 1 otherwise,
by taking the limit of the Möbius product.
The pure 7-power conductors are all square for
odd-square degrees by the harmonic-tree result of
#512 at p=7. Since each prime-power chain in an
odd square degree has even length, the separate
nontrivial unit classes in band 6 cancel in total,
as expected from #13/#32's aggregate statement.

Actual ramified strict-Q3 n=329²=108241 lies in
band 6. At p=7 the two nontrivial conductor factors
are exactly 47 and 2209; they cancel. The checker
also independently computes 148 non-pure band-6
resultants from their cyclotomic polynomials.

## Sharp band-3 controls and replay

At n=29315²=859369225, d=5*11*13=715 contributes
the nonresidue 3. At n=83655²=6998159025,
d=3*5*11*13=2145 likewise contributes 3. Both degrees
meet strict Q3 and the actual third 7-adic band;
the numbers displayed are normalized representatives
up to nonzero squares, not full integer norms. These
examples show the support cap can be attained and do
not claim new degree coverage.

Replay `node Yamamura/Research/check_septadic_band_three_conductors.js`.
Hosted V8 PASS: 24 residue classifications, 150 direct
cyclotomic polynomial comparisons, 15000 exact odd
conductor checks with 3718 explicit support assertions,
two sharp band-3 degrees, all 1200 fifth-band unit residues
and 14 ANF slices, 314 high-5 support assertions and two
sharp band-5 degrees. Lean/cache/test harness/
Lean 4.36.0 compiles `Yamamura.Research.SeptadicConductorParity` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.SeptadicConductorParity` and `Yamamura.Target`; import/axiom audit clean).
and weighted difference lemma, then the arithmetic bridge.
First mathematical goal: use the restricted support to
control cancellation or find an uncancelled factor in
other bands; it does not select a prime for an arbitrary
prescribed square degree.

## Lean verification status

`Yamamura.Research.SeptadicConductorParity` compiles under Lean 4.36 and is kernel-checked: nonresidue pair cancellation `(ab)^k = 1` when `a^k = b^k = −1` — the band-6 pair cancellation input, Möbius complement splitting for filtered character sums, exact control arithmetic (47² = 2209, nonresidue certificates), and the septadic square table. Registered as graph node `septadic-conductor-parity-input`. The finite Möbius/weighted valuation bridge and witness existence remain unformalized.
