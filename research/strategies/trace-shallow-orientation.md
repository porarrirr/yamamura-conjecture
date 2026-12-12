# The shallow reciprocal trace and an actual gap-two shared-odd collision

Mathematical exploration for #1 (target, strict-Q3 odd squares).
This refines #850 where the trace roots alone do not recover the
orientation at p≡3 mod 4. It also gives actual harmonic inputs with
the two parity phenomena at the **same** odd prime and in distinct
conductors. It does not decide the situation at every prime.

## A trace-only, but not trace-root-only, local formula

Take odd p not dividing n. Let A=p^e F_n, p^e≤n<p^(e+1) if p≤n
and e=0 otherwise. Let z,z^-1 be a nonidentity pair of n-th roots
in an unramified splitting field. Put y=z+z^-1, Delta=y²−4. It is
a unit, since n is odd and prime to p. In the unramified trace field,
write

    A(z)=a+bz,  A(z^-1)=a+bz^-1,
    S=2a+by, U=b, N=a²+aby+b²=(S²−Delta U²)/4.

The smaller of the depths of A(z),A(z^-1) is
k=min(v_p(S),v_p(U)): the change of coordinates uses only units
2 and z−z^-1. The other depth is l=v_p(N)−k. This detects
unequal depths even without orienting z; if k<l then modulo p
the first divided entries s=S/p^k and u=U/p^k are both units
and s²=Delta u². An inert pair has equal depths.

If k,l have different parity, the selected odd-depth root z_o
need not be lifted. The deeper root z_d satisfies
u(z_d−z_d^-1)=−s in the residue field; choosing the shallower
root flips this value. Put theta=T_((n+1)/2)(y), where
T_j=z^j+z^-j. If h=z^((n+1)/2), then h²=z and
1+z=h(h+h^-1); h is an odd-order unit, hence a square.
Consequently over the residue trace field the orientation is

    chi(1-z_o) = chi((-1)^k s u theta).

Indeed (1-z)(1+z)=−z(z−z^-1); character of a unit equals that
of its inverse and z itself is square. The selected branch is
deeper for even k and shallower for odd k, explaining (-1)^k.
The root z_o lies in the trace residue field in this case: a
Frobenius return that switched the branches would preserve depths.
The missing sign at p≡3 mod 4 is therefore recovered by the
actual first divided antisymmetric coefficient, not by y alone.

If both depths are odd the pair contributes chi(2-y) to the
orientation, including inert pairs; if both are even it contributes
nothing. For the odd angular unit use N/p^(k+l) if both are odd,
use s if the shallower branch is the unique odd branch, and use
(N/p^(k+l))/s if the deeper branch is the unique odd branch.
Use 1 when both are even. All these are units in the trace field;
take residue norms to F_p. The full divided unit always uses
N/p^(k+l), even when neither branch is odd.

## Put both signs together without factoring oriented roots

Let Q_a be the trace polynomial for differing depth parities and
Q_b that of pairs with both depths odd. The odd-contact discriminant
character is

    chi(disc(Q_a)) * chi(Res(Q_b,Y²−4)).

On the asymmetric block, passage to the trace is a bijection of
Frobenius sets. On the both-odd block the product of the two-root
discriminants contributes Res(Q_b,Y²−4), while every cross
resultant contributes a square. Equivalently this is the parity
of the Frobenius permutation, as in
[Conrad's discussion of Pellet's formula](https://kconrad.math.uconn.edu/articles/texel.pdf).
The replay tests the formula against counting split and inert
Frobenius cycles independently. Combining it and the odd angular
unit with #844/#850 gives the first Hasse sign; multiplying by
the orientation character gives the second. On any homogeneous
trace-depth stratum the orientation factor is just
Res(Q_kl,(-1)^k s u theta), so aggregating the character needs no
choice of oriented roots and no irreducible factorization once
the trace-depth strata and divided polynomials are given.

## Exact evaluation in small trace quotients

With U_j=(z^j−z^-j)/(z−z^-1), the stationary trace polynomial is
G=U_(h+1)+U_h, h=(n−1)/2. Compute paired U's by binary recurrence.
For H the leading-band polynomial, use the two trace coordinates
for H(z)H(z^-1) to find the contact divisor of G and take the
regular product by a short quotient/resultant. Only lift the
contact trace factors, one unramified trace algebra at a time.
The lifts use Newton on G (simple roots); its derivative is
computed by working modulo the square of the residue factor.
For the divided digits of A, group terms by p-valuation j and
write each prime-to-p denominator as r+pt. Expand the inverse
as an exact finite geometric series modulo p^k; the weighted
geometric moments of t are computable by binary concatenation.
All multiplication is in the two-coordinate algebra z²=yz−1;
there is no root-field split or choice of z. This implementation
does factor the small trace contact divisor for the lifts; the
previous resultant aggregation statement is separate.

## Actual gap-two shared-odd collisions

The exact replay obtains these locally square cases at tame p.
Here depths are for the scaled polynomial; at each p the stated
two roots are the entire nonidentity stationary set.

| odd square root s (n=s²) | p | orders | depths | divided digits | determinant (depth, unit) | both Hasse signs |
|---:|---:|---|---|---|---|---|
|1,818,615|19|3, 9|1, 3|4, 2|(4, 11)|(+1,+1)|
|980,876,310,381|109|9, 27|3, 1|17, 61|(4, 61)|(−1,+1)|

The p=109 example has first four base-109 digits (37,31,10,1).
The roots are 27 and 80, respectively. They realize shared odd
valuations, difference 2 mod 4, local squareness, and the pair
(−1,+1) all simultaneously, in genuinely different packets.
Nevertheless at p=7 there is no stationary contact and the
normalized unit is 6, a nonsquare. Likewise the p=19 example
has a noncontact unit 3 at 7. These are counterexamples to
forbidding the **local** coexistence, not counterexamples to
Yamamura or certificates for the complete all-prime collision set.
A separate reciprocal-pair test at s=945993,p=103 checks that
the shallow odd side (1,2) is selected; at s=988904667,p=103
the pair (1,3) is itself locally square.

## Recurrence of the p=109 profile

In fact this exact local configuration, **and** the nonsquare
unit at 7, occur on a set of odd square roots of positive lower
natural density. Here is a qualitative recurrence proof, not a
claim that all collision places are preserved.

For each of p=109,7 fix the anchor leading band b. For p=109,
also fix four leading base-p digits. Once e≥4, the four
prime-to-p harmonic rows through precision p^4 at the split
Teichmüller roots 27 and 80 depend only on those digits:
z^p=z, the constant p^e vanishes, and the row lengths are
floor(n/p^(e-j)). The complete stationary set and regular
unit depend on b and n modulo a fixed period. To see this
without factoring large polynomials, compute the power X^n
modulo H(X) D(X), where D=(X−1) times the anchor stationary
factor (take the latter to be 1 at 7). On the zero-root
primary part the power is zero for large n. The other
residue algebras have finite unit groups, giving a common
period for their powers. The quotient by the monic D gives
the regular resultant; include 2(p−1) in the period for
the degree sign and leading coefficient, and p to exclude
degree primes. Constraining s to the anchor class modulo
twice the product of the two periods preserves both periods
for n=s² as well.

The integer shifts t for which
t*(log_109 2, log_7 2) is close to (0,0) modulo 1 have bounded
gaps. Indeed any rotation on its compact orbit closure returns
to an open neighborhood of zero with bounded gaps (a finite
subcover by inverse translates). This requires no linear
independence of logarithms. For such t, a fixed small
multiplicative interval around n0*2^t lies wholly in the
anchor's Q3 band and in both of the required leading-digit
windows: the anchor is strictly inside all its windows
(it is coprime to 7 and 109). The interval of square roots
has length comparable to 2^(t/2). Intersect with the one
CRT class for s; the bounded gaps give a fixed positive
lower density. All calculations above apply throughout
that set, but new collision primes outside 7 and 109
remain unclassified.

## A second anchor where all smaller odd primes are silent

The original external p=7 witness is not forced by the p=109
pattern. Keep the four base-109 digits and impose the anchor CRT
class described above. More explicitly, the factors of
H(X)(X−1)(X−27)(X−80) have degrees 1,1,1,1,34 with
multiplicities 1,1,2,2,1 respectively. For s use the anchor
class modulo

    2 lcm(216,109,109^34−1).

This preserves the p=109 regular resultant, the complete
stationary set, and the split leading digits. Exact interval
intersection at exponent e=93 makes p=7 band 1 (square unit),
while a nonidentity contact at 13 has odd depth 1. This
certifies that the original witness at 7 can disappear.

At exponent e=300 intersect the Q3 and prescribed p=109
intervals with the band-1 intervals at 7,13,17,19,23, then
round the lower square-root endpoint upward in the same CRT
class (one extra period avoids degree primes among that panel).
The resulting 1018-bit root has the exact p=109 pattern, but
**every odd prime below 31 is locally square**. For the
unramified primes 5,7,13,17,19,23,29 the value is a unit 1
with no contacts. The two remaining primes, 3 and 11, divide
the degree, but have no tame contacts, including identity.
Their tame regular resultants are both 1 under p-power
normalization. Indeed, with n=p^a m, the nonidentity tame
product reduces to the resultant raised to p^(e+a), hence
unchanged over F_p, and the identity fibre contributes
H(1)^(p^e*(p^a−1))=1. At 3, H=X; at 11, H=X(X+2)/2
and the exact unit is
2^(-(m−1))*((−2)^m−1)/(−3)=1 modulo 11.
At p=31 there is no contact and the unit is 3, a nonsquare.
The 1018-bit example is deterministically reconstructible from
e and the congruence, without storing a large integer literal.

The same recurrence proof applies with the larger finite set
of primes (including p=31): use a torus coordinate log_p 2
for each p. For a degree prime additionally fix v_p(s) and
the prime-to-p part of s modulo the required tame period by
a stronger CRT congruence. Only the no-contact unit
calculation is used at those two primes. This gives a
positive lower density of roots with the quiet panel and
the specified p=109 collision, **not** a statement about an
arbitrary finite panel or about the entire collision support.

## Verification and remaining obligation

Lean 4.36 checks the pair norm and the deep/shallow marker
identities and half-trace identity. The valuation, unramified
lift and character steps are paper proofs. Exact Python-FLINT
replay checks the trace formulas, direct small Horner controls,
synthetic orientations, and actual rows above. Optional
`--direct` uses the SHA-pinned #846 helper to independently
re-evaluate the stationary support, digit and signed products,
including the longer p=109 band sums (120.1 s in the
independent original-variable replay). The default exact
checker including the quiet panel runs in 0.66 s, peak
60448 KiB on Python 3.12.16 / FLINT 0.9.0 / SymPy 1.14.0.

```sh
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 Yamamura/Research/check_trace_shallow_orientation.py
curl -fLsS https://raw.githubusercontent.com/porarrirr/yamamura-conjecture/7867061406ef5363af8d8d06edb67614e682f05e/Yamamura/Research/check_ramified_collision_radicals.py -o /tmp/local846.py
python3 Yamamura/Research/check_trace_shallow_orientation.py --direct /tmp/local846.py
```

First unresolved mathematical goal: a coefficient-dependent
constraint tying these possibilities to the **entire** collision
support for an arbitrary prescribed degree, or producing a
rational nonsquare witness on its complement. Local exclusions
of the simultaneous pattern cannot supply that constraint.
