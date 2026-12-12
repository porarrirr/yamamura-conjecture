# Full packet squareclass rank at variable prime-power square degrees

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7648244114),
target/exploration. Related to #151, #251, #297, #591, #611,
#735, #736 and #738. No changes to the fixed target, selected route,
proof graph or verifier.

## Uniform full-rank family

Fix any integer a≥1 and any finite set S of rational primes.
There is a positive-lower-density set of primes p such that

* n=p^(2a) lies in strict Q3;
* all 2a actual cyclotomic stationary norm packets of conductors
  p,p²,...,p^(2a) are units at every prime in S;
* the **2a rational squareclasses of the actual packets are
  linearly independent**.

In particular every nonempty subset-product of the packets is
nonsquare. The total discriminant has a genuine rational prime of
odd valuation outside S, and at least 2a distinct rational primes
outside S occur to odd valuation in some packet. Those primes are
also different from p. The latter count does not claim 2a odd
valuations in the *full* product; rank of packet support and total
valuation parity are different. All witnesses may be unlocated.

This is full rank for **every fixed exponent** with the base prime
variable, not an increasing partial rank on one fixed-base tower
as in #591. It does not solve a prescribed prime square or provide
a cutoff growing with n as in the stronger asymptotics for different
families in #611.

## Exact Band-2 packet characters

Let r be an odd auxiliary prime >3 with r≠p, and suppose n is in
Band 2 at r. After clearing the highest denominator power of r,
the leading harmonic row is H_2(X)=X(1+X/2), with its Frobenius
substitution. That substitution permutes the roots in each
stationary packet. The possible rational unit rescaling has even
exponent in each norm and is irrelevant to its Jacobi sign.
For any odd d>1 dividing n, therefore, the residue character of
the packet is the Legendre symbol of Phi_d(-2):
the factor X has norm 1 and the factor 2^{-phi(d)} is square.

Choose the new base prime p≡3 mod(r−1), with r≡2 mod3. For d=p^j,

    Phi_(p^j)(-2) = ((-2)^(p^j)-1)/((-2)^(p^(j-1))-1)

as a cyclotomic polynomial identity in the usual quotient form.
Modulo r (provided the denominator is nonzero), this has the
same residue as the positive integer

    D_j = (2^(3^j)+1)/(2^(3^(j-1))+1)
        = x_j²-x_j+1,     x_j=2^(3^(j-1)).

The premise that the denominator is a unit excludes only the
prime factors of finitely many fixed integers 2^(3^i)+1. A
favorable row in fact needs nonzero D_j too, and those factors
are excluded as well. Thus the whole actual packet-sign row can
be prescribed by the symbols (D_j/r) for j=1,...,2a.

## Why the D_j give independent signs

D_1=3. For j≥2, x_j≡8 mod72 (cubing fixes this residue), hence
D_j≡57 mod72. In particular v_3(D_j)=1, and
D_j/3≡19 mod24, so D_j/3≡3 mod8 is not a square.

If an odd prime l≠3 divides D_j, then x_j^3=-1 modulo l and
x_j≠-1. Its order is exactly six: orders 1 and 3 contradict
the negative cube, and order two would give x_j=-1. Since
x_j=2^(3^(j-1)), the order of 2 modulo l is exactly 2·3^j.
Thus no prime other than 3 divides two different D_j. Every
D_j for j≥2 has at least one odd-exponent prime outside 3
that occurs in no other D_i. Together with D_1=3 this proves
independence of all the auxiliary squareclasses, without
supposing their primitive primes are non-Wieferich.

Moreover any desired sign vector is achievable by a reduced
prime residue class with r≡2 mod3. That congruence leaves
(3/r) freely selectable by r mod4. For each j≥2 assign the
quadratic character at one private odd divisor of D_j/3 to
obtain the desired remaining sign, fixing the other residues
and using reciprocity with the already chosen mod-4 class.
These independent conditions combine by CRT. This is an
existence proof of the classes, not a bound on their moduli.

## Compatible auxiliary sizes and full rank

Choose a real reference size X_* arbitrarily large with strict
Q3 dyadic ratio and Band 1 on every prime of S. Such sizes
come in fixed-width log windows with bounded gaps: take
simultaneous continuous returns close to zero modulo all the
logarithmic periods, then shift by log(13/8) as in #738.
Choose 2a distinct auxiliary primes r_i in the interior of
(X_*/3,X_*/2), one from each of the residue classes whose
sign vector is negative in position i and positive elsewhere.
The fixed-modulus PNT in progressions gives these primes once
X_* is large. At the reference size all the new primes are
in Band 2, and all strict conditions hold in an open
neighborhood of log X_*.

Now hold every r_i fixed. The combined continuous torus
already has the desired target in its orbit: it is the point
at log X_*. Translating simultaneous near-zero return windows
gives bounded-gap log windows of fixed positive width on which
all those conditions persist indefinitely. In each sufficiently
large window take a prime p with

    p ≡ 3 mod lcm_i(r_i−1).

It is a **reduced** progression since every r_i≡2 mod3.
The map log n = 2a log p sends the windows to fixed-ratio
intervals in p with bounded gaps on the log scale. Again the
fixed-modulus PNT, this time for p, gives positive lower
relative density. This use of a real reference point before
fixing the auxiliary primes avoids any hypothesis about the
linear independence of three or more reciprocal logarithms.

The resulting packet-sign matrix is the identity over F2
using negative=1. If v_l is the vector of actual rational
valuation parities in the packets at a prime l, the i-th sign
row is a linear combination of the v_l with coefficients
given by (l/r_i). Thus the v_l span all 2a dimensions. They
cannot all have even coordinate sum, so some actual full
discriminant valuation is odd. A Band-1 prime contributes
only a monomial to the cleared resultant and is absent from
all packets. At p itself the highest denominator term is
also monomial, since the degree is p^(2a); all packets are
units. This proves the stated support conditions, without
asserting that any of these rational primes exceed the
varying degree.

The crucial dependency is variation of p **after** the
auxiliaries have been fixed. It cannot be turned into a
practical choice for each specified p merely by swapping the
order of the quantifiers; the 2a independent residue-class
conditions would then be uncontrolled.

## Exact controls and verification

* At p=7283 and a=1, n=53042089, the two actual Band-2
  rows at 29 and 11 are (-,+) and (+,-).
* At p=1239224462083 and a=2,
  n=2358304669685609995057268443766338472724157834321,
  the actual rows at (4973,83,2663,1571) are the four
  standard sign rows, respectively. Both examples are strict
  Q3 and every prime through 7 is in Band 1.
* Three small independent controls construct the actual
  normalized polynomial modulo the auxiliary prime and
  check individual direct resultants against the ratio.
  Primality of the two displayed root primes is trial-checked
  in the replay.

    python3 Yamamura/Research/check_band_two_full_rank.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Python 3.12 / FLINT 0.9. Lean verifies the ratio polynomial,
the order-six conclusion, the modular limb and the nonsquare
cofactor residue. The CRT, Dirichlet distribution in fixed
progressions, torus argument, and arithmetic relation to the
resultant are written proofs and exact controls. First open
obligation: replace variable-base compatibility by an actual
sign or odd-valuation witness at every prescribed hard degree.
