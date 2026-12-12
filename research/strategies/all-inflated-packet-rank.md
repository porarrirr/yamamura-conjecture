# All grouped (p)-layers separate on prime extensions of every odd-square core

[Scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7648330362).
Mathematical exploration on the fixed target. Related #483, #582,
#595, #599 and #738. The fixed core is arbitrary; the new prime in
the degree is variable. No claim is made about an arbitrary
*prescribed* final degree.

## Statement

Fix a positive odd square (m), an integer (age1), and a finite
set of rational primes (S). There is a set of primes (p>m) of
positive lower relative density such that
[
        n=m p^{2a}quad	ext{is in strict Q3}.
]
For (e=1,ldots,2a), let (P_e) be the product of the actual
positive LCM-cleared cyclotomic resultants at conductors (d p^e)
with (dmid m). Include also (P_0), the product for (d>1)
dividing (m), if (m>1). The resulting (2a+mathbf 1_{m>1})
positive rational squareclasses are linearly independent.
Moreover all the packets are units at every prime of (S) and
at every prime dividing the new degree.

More precisely, one may prescribe **any finite binary table**
of packet characters at distinct auxiliary primes (r_i); the
(r_i) are chosen before (p), and can all be made arbitrarily
large. Taking an identity table proves the stated independence.
This extends the two-new-layer shape of #582 to every exponent
and uses the fixed-reference Band-2 scheduling of #738. It does
not extend #582's logarithmic density-one claim or #595's
above-the-varying-degree bound.

Every nonempty product of grouped packets has an actual odd
rational valuation at a prime outside (S) and outside the
degree primes. Equivalently, the grouped packets may be made
independent modulo the span of any fixed finite list of rational
squareclasses by putting their prime factors in (S). There
are at least (2a+mathbf 1_{m>1}) distinct rational primes
giving independent packet parity rows. The valuation of the
**full** discriminant is odd at at least one of them, but
not necessarily all of them. We do not claim that a witness
exceeds the varying degree (n).

## The cubic seed identity

Let (x=2^m), and define the positive integers
[
 C_0=3(x+1) quad(m>1),qquad
 C_e=y_e^2-y_e+1,quad
     y_e=x^{3^{e-1}}quad (1le ele 2a).
]
The cubic identity
[
 (y+1)(y^2-y+1)=y^3+1
]
shows why they separate. If an odd prime (ell
e3) divides
(C_e) for (ege1), the next (y) is (-1) modulo
(ell); every later (y) remains (-1), where the cubic
factor is 3. Similarly a divisor other than 3 of (C_0)
puts the first (y) at (-1). Thus **any prime other than 3
divides at most one of these seeds**. They are all odd.

For every (ege1), (y_eequiv-1mod3) and evaluating the
three possibilities modulo 9 gives (C_eequiv3mod9).
If (y_ege8), then (C_eequiv1mod8). If all of its prime
exponents outside 3 were even, it would be (3z^2) with (z)
odd, giving (3mod8), a contradiction. So every such
seed has a private prime outside 3 with odd exponent.
The sole smaller case is (m=1,e=1), where (C_1=3), and
all later seeds have private primes outside 3.

For (m>1) an odd square, (C_0equiv3mod8) is nonsquare
and (v_3(C_0)=2+v_3(m)) is even. To see the latter, write
(m=3^b u), (3
mid u), (u) odd. Its being square gives
(b) even. The order of 2 modulo 9 is 6; (2^u+1) is
3 or 6 modulo 9, hence has 3-adic depth one. Each cubic
inflation adds exactly one via the identity and the
depth-one cubic factor. This proves the formula. Thus an
odd valuation of (C_0) is also at a private prime outside 3.

In particular all retained (C_e) are independent over
(mathbb Q^{	imes}/mathbb Q^{	imes2}). In fact the
prescribed signs at (requiv2mod3) follow directly by
quadratic reciprocity and CRT. In the nontrivial-core case
fix (requiv5mod12), and assign the residue and
nonresidue classes at the private primes as needed.
In the trivial-core case, choose (requiv5) or (11mod12)
to set the requested sign of 3 first. At each remaining
private prime, quadratic reciprocity has a known sign
because (rmod4) is fixed, so the requested sign still
can be set. Set the remaining odd-prime residues to
nonzero fixed values. Each row thereby specifies a
reduced residue class of a fixed modulus. No unproved
independence of logarithms or of prime splitting is involved.

## Actual characteristic signs

Write (A_n=L_n F_n), where (F_n=1+sum_{j=1}^n X^j/j).
In the polynomial ring over (mathbb Z) the nonidentity
critical polynomial is the product of the packet polynomials
[
 G_m(X)=1+cdots+X^{m-1},qquad
 B_e(X)=rac{X^{m p^e}-1}{X^{m p^{e-1}}-1}
       =sum_{j=0}^{p-1} X^{j m p^{e-1}}quad(ege1).
]
Here (G_1=1); the factorization into cyclotomic polynomials
is exactly the grouping in the statement, since (p
mid m).
Each nontrivial packet polynomial is monic, of even degree,
and has constant term 1.

Choose an odd auxiliary prime (rge5), coprime to (mp),
and put the eventual degree (n) in Band 2 at (r): with
(R=r^h) the largest (r)-power (le n), require
(2Rle n<3R). Then (hge1) and reduction of (R F_n)
gives (H_2(X)^R) where (H_2(X)=X(1+X/2)).
Indeed only the two (R)-multiple coefficients survive and
the affine constant becomes zero. The leading LCM unit
scales each even-degree norm by a square. Frobenius fixes
the finite-field resultant value: its (R)-th power equals
it in (mathbb F_r). For any packet polynomial (B),
[
 operatorname{Res}(B,H_2)=2^{-deg B} B(-2)
 quad	ext{in }mathbb F_r.
]
The sign from (operatorname{Res}(B,X)) and the sign on
(B(-2)) are both (+1) since (deg B) is even and
(B(0)=1). Thus the character is precisely that of (B(-2)).

Now impose (pequiv3mod(r-1)) and avoid the finitely many
auxiliary primes dividing a seed or (2^m+1).
The old packet gives (G_m(-2)=(x+1)/3), of squareclass (C_0).
For the new packet the ratio specializes to
[
 B_e(-2)equiv
 rac{2^{m3^e}+1}{2^{m3^{e-1}}+1}=C_e
            pmod r .
]
These divisions are legal, since the previous cubic
identity and avoidance ensure all denominators are units.
This equality links the independent integer seeds to
the **actual** LCM-cleared stationary resultants, not to a
formal or synthetic parity matrix.

## Place the probes before the recurrence

The reference-size step is adapted from #738. In the continuous
flow with clocks (t/logell), (ellin Scup{2}), near-zero
returns have bounded gaps by compactness of the flow closure.
Shift by (log(13/8)) after taking a small enough neighborhood.
This gives arbitrarily large real reference sizes (X_*) strictly
inside Q3 and Band 1 on the pool. Add all primes dividing m to S.
For each chosen binary row, the fixed reduced AP found above has
primes (r_i) inside ((X_*/3,X_*/2)) for large (X_*) by the
fixed-modulus prime number theorem in AP. Take them distinct
and beyond all finitely many bad primes. At this **single**
reference size they are all strictly in Band 2.

Hold these (r_i) fixed. Include their clocks in the flow;
the reference vector is a point of the combined orbit, so
translates of sufficiently close returns produce fixed-width
log-size windows with bounded gaps around the reference bands.
Write (log n=log m+2alog p). These become bounded-gap,
positive-width log windows for (p). Impose the one fixed
progression
[
 pequiv3mod operatorname{lcm}_i(r_i-1).
]
It is reduced because every (r_iequiv2mod3).
The fixed-modulus prime number theorem in AP gives positive
lower relative density: every sufficiently large endpoint
contains a full favorable interval of fixed relative width
within a fixed multiplicative distance below it, and that
interval contributes (gg X/log X) primes at scale (X).
Exclude the finite degree and probe exceptions. This
uses only compact recurrence, not independent frequencies.

Band 1 at the pool makes all packets units away from the new
degree prime: the leading polynomial is the monomial (X)
after Frobenius. At (p>m), the normalization is (H_m(X)^{p^{2a}}).
As in #738, (H_m) is nonzero at all m-th roots, by
(operatorname{Re}(H_m(z)/z)>0) from its integral formula.
Hence (operatorname{Res}(X^m-1,L_m H_m)
e0); avoid its
finitely many prime factors. Every (B_e) at p reduces to
((X^m-1)^{p^e-p^{e-1}}) and (G_m) divides (X^m-1);
all packets are therefore units at the added degree prime
as well.

An identity sign table proves that every nonempty packet product
is a nonsquare positive integer. Their mod-two prime exponent
columns have full rank; any row basis consists of distinct primes
outside the pool and degree. For the full product, the
discriminant prefactor is a rational square at the odd square
degree, so at least one actual rational odd valuation survives.

## Replay and exact controls

Python 3.12.16, FLINT 0.9.0, SymPy 1.14.0:

```sh
python3 Yamamura/Research/check_all_inflated_packet_rank.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

69 direct finite-field stationary packet resultant comparisons
check the geometric evaluation with actual leading rows.
The large controls use independently computed cubic and
geometric signs, exact integer band powers, and recursive
Lucas certificates for the chosen degree primes. Representative
anchors:

| Core | Exponent (a) | Degree prime (p) | Rank | Auxiliary primes |
|---|---:|---:|---:|---|
| 1 | 1 | 113683 | 2 | 5,41 |
| 9 | 1 | 38723 | 3 | 5,41,89 |
| 25 | 1 | 849671370127200547 | 3 | 17,47,113 |
| 1 | 2 | 4291657417401761003 | 4 | 5,41,89,101 |
| 9 | 2 | 7019231425504057763 | 5 | 11,53,71,89,113 |
| 1 | 3 | 2640888507403 | 6 | 5,41,53,89,101,131 |

At the rank-six (2640888507403^6) anchor, all packets are
independently checked to be units at every prime through 13
and at the degree prime; hence six distinct primes greater
than 13 give independent valuation rows. This is not an
identification of those primes or an above-degree claim.

Lean checks the cubic and parity algebra and concrete rank
and band-power calculations. The number-field/resultant
interpretation, infinite prime distribution and actual
large arithmetic are written/exact, not a kernel endpoint.
The first unresolved obligation remains a selector at the
original **prescribed degree**, where its prime multipliers
cannot be put into chosen progressions.
