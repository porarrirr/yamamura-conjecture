# Factorwise septadic parity in the third leading band

Refs #1 ([scope 7573418705](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7573418705)), #13/#510/#512. Mathematical research, exploration. #13 gives the total 7-adic bit; this note gives each actual factor and proves a sharp support restriction.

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

## Sharp actual controls and replay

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
and two sharp actual degrees. Lean/cache/test harness/
full verifier NOT RUN. First formal goal: the finite ANF
and weighted difference lemma, then the arithmetic bridge.
First mathematical goal: use the restricted support to
control cancellation or find an uncancelled factor in
other bands; it does not select a prime for an arbitrary
prescribed square degree.
