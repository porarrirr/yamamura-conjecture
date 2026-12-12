# Whole-stack Witt reduction and simultaneous ramified cancellation

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7653409925).
This uses the actual angular calculation of [#705](https://github.com/porarrirr/yamamura-conjecture/pull/705),
the layer trace of [#754](https://github.com/porarrirr/yamamura-conjecture/pull/754),
the marked seed of [#760](https://github.com/porarrirr/yamamura-conjecture/pull/760)
and the short tame resultant of [#801](https://github.com/porarrirr/yamamura-conjecture/pull/801).
The new step sums the entire ramification stack in the Witt group,
rather than leaving two lines for *each* layer. It also tests both
shared-odd cancellation channels at once when their primes **divide
the same actual degree**. The full conjecture is not claimed.

## 1. Compress all depths, independently of ramification height

Fix an odd square n and an odd p. Put n = m p^v with p not dividing
m, a = floor(log_p n), and A = p^a F_n. The exponent v is even and
m is a square. For each tame root y^m=1, let K = Q_p(y), let
a_y=A(y)=p^d u (u a unit), and put delta = 1 if y=1 and 0 otherwise.
The number of scalar layers of #705 is the integer
```
ell = max(0, min(v, floor((a+v+2-delta-d)/2))).
```
Write W_j = a+v+2-delta-2j. The remaining layers are angular.
Their angular order r is constant across the orbit; r=1 at identity,
and r=1,2,3 at a nonidentity orbit as in #705.

For an unramified coefficient c and epsilon in {0,1}, write
`B(c) = <c,-p c>` over K. For r=2, choose the unit c with residue
the leading coefficient of (T-1)^2 in the #705 leading polynomial,
at the conjugate for j=v. Explicitly, with Y = y-bar^(p^(v-1)),
```
c-bar = -m (Y^p-Y) / (2 (Y-1)(Y^p-1)).
```
It is nonzero by the condition r=2. Only its squareclass matters,
so the initial Frobenius conjugate may equally be used. Let
theta=1-y for the twisted form and theta=1 for the untwisted form.

**Nonidentity.** The sum over this entire orbit, including its tame
line, is Witt-equivalent over K to
```
<p^ell a_y theta>   plus
B((-1)^a c theta) exactly when r=2 and ell is odd.
```
This uses at most **three** K-lines, however large v or d may be. If
r is odd, the wild sectors merely toggle the valuation parity of
the one surviving line. If r=2 and ell is even, they are all neutral
after including the tame line. The single remaining binary form
when r=2 and ell is odd is the only case that can change the Witt
class beyond retiming the tame p-power.

**Identity.** There is no tame line. If ell is even, both forms are
hyperbolic. If ell is odd, the respective representatives are
```
<p a_1,-a_1>,       B((-1)^(a+1) m).
```
In particular the all-depth even-prefix identity removal is also a
Witt equivalence, not just equality of the Hasse signs. For v=0 the
identity contributes nothing and the rule does not require d.

### Proof

In the scalar prefix the quotient of each actual weight by the
center's weight is a square, by #705 and odd residue characteristic.
When y is nonidentity this applies to the twist as well, because
(1-y t)/(1-y) reduces to 1 on the wild layers. Include the tame
line and use the full p^ell-th torsion algebra over K. Its
unweighted trace form in the monomial basis has one line
`<p^ell>` at index 0 and the pairs of indices i,p^ell-i, which
are hyperbolic. This leaves the single claimed line.

For y=1, the untwisted scalar prefix is the *punctured* torsion
algebra: the missing identity line has value a_1. Subtract it
in the Witt group, giving `<p^ell a_1> - <a_1>`. The twisted
scalar prefix is hyperbolic over K for **any** odd torsion size
t=2h+1 and constant center. To see this directly, on the quotient
by S_t the trace-pairing entry for exponents with sum k is
`t [t|k] - t [t|(k+1)]`. The h independent vectors
`X, X^2, ..., X^(h-1), 1+X^h` are totally isotropic: the
only two nonzero terms in the last norm are t and -t. The form
is nondegenerate because the twist is nonzero off the identity.
This gives a maximal isotropic space in rank 2h.

On an angular layer the odd-degree transfer from K(t_j) to
K(T), T=t_j^(p^(j-1)), leaves the coefficient p^(j-1)
times the descended weight, modulo hyperbolics. Use the
uniformizer pi with pi^(p-1)=-p and pi/(T-1) a residue-one unit
as in #705. If the angular exponent is odd, the trace of the
line in the pi power basis pairs complementary exponents with
no fixed indices, hence is hyperbolic. If it is even, its
Witt class is the two lines
```
B((p-1)(-1)^(W_j+j-1) c_j)
```
where c_j is the unramified angular coefficient of the weight,
including the twist. At y≠1 it is c times theta up to a square:
for r=2 the formula for c_j is Frobenius conjugate across layers,
and Frobenius preserves the residue squareclass. As W_j has
constant parity, consecutive layers have opposite coefficients.
Thus they cancel as two opposite pairs. If one remains, take
j=v (even); -(p-1) has residue 1, leaving B((-1)^a c theta).
Exactly when ell is odd, the angular suffix is odd in length.
At the identity the untwisted angular exponent is one. For the
twist it is two and the coefficient is m, since the leading
coefficient -m of T-1 is multiplied by -(T-1); the same pairing
gives the representative B((-1)^(a+1)m). This proves all cases.

The transfer of a hyperbolic plane from K to Q_p stays hyperbolic:
the half-dimensional isotropic K-subspace becomes a
half-dimensional isotropic Q_p-subspace. Consequently after
transferring the short lines, restore the total rank n-1 with
hyperbolic padding if determinant or Hasse, rather than merely
Witt class, is needed. The same proof works for twists 1-X^b
when gcd(b,n)=1 and p does not divide b: use 1-y^b at nonidentity
and multiply the identity's angular binary coefficient by b.

### The nonlinear even-angular anomaly cannot change the Hasse ratio

For r=2 and ell odd, set C0=(-1)^a c. Relative to the tame line
the change is B(C0 theta) - B(a_y theta) in the Witt group.
It is the binary tensor
`<C0 theta,-a_y theta> tensor <1,-p>`.
Its hyperbolicity is equivalent to the single sign
`chi_K((-1)^d u/C0)=+1`, by the local norm test for K(sqrt p).
In particular this criterion is independent of theta.

More precisely, after transfer to Q_p, compare with the tame
line padded to the original rank. The determinant squareclass is
unchanged and the **same** Hasse multiplier
`chi_K((-1)^d u/C0)` applies to both weights. This can be seen
without corestriction of quaternion algebras. Write f=[K:Q_p],
beta=chi_p(-1), rho=beta^f, and A0,C1 for the residue characters
of u theta and C0 theta in K. For even d the changed form
has nonunit dimension 2f, giving multiplier A0 C1. For odd d
both forms have nonunit dimension f, giving multiplier rho A0 C1.
In this comparison the added padding for the old line is even;
for the three new lines it has parity f, because p^v=1 mod 8.
The sign from the finite-field trace discriminant cancels in
each comparison. Since the full orbit determinant class has
not changed, all Hilbert cross terms with other orbits are also
unchanged. Thus this potentially deep sector can flip the two
signs together but cannot supply a discrepancy between them.

If the full determinant is locally square, this yields the
following particularly short relative sign:
```
epsilon(twisted)/epsilon(untwisted)
 = I * product_(y != 1) chi_K(1-y)^(d + ell [r odd]),
I = 1 for even identity ell,
I = chi_p(u_1) chi_p(-1)^(a+d_1) otherwise.
```
Here the product is over unramified tame orbits, not all individual
conjugates. Indeed the lone K-line of valuation d+ell changes its
local Hasse and cross terms by the marker to that valuation parity
under a square full determinant. For r=2 with ell odd use the
unchanged ratio compared to the original d-line instead. For the
identity the two binary representatives have the same determinant,
so only their own sign ratio remains, with no cross correction.
The formula gives no universal value for this product.

### Consequences for exact local evaluation

If f=[K:Q_p], trace of a unit line over K has unit determinant
character (-1)^(f-1) times the quadratic character of its coefficient
over the residue field (finite field trace Vandermonde). Thus for
a line with coefficient p^e times a unit, put f on the nonunit
dimension iff e is odd, with that determinant character. If r_0
is the resulting total nonunit dimension, s_1 and s_0 the two
unit determinant characters of the nonunit and unit blocks, and
beta=chi_p(-1), the Hasse invariant is
`beta^binom(r_0,2) s_1^(r_0-1) s_0^r_0`.
Every padding plane contributes beta only to s_0.

All regular nonidentity centers have d=0, hence stay in the
unit block. Its untwisted determinant character is
`chi_p(disc(G) C)`, where G is the short tame contact factor
and C is the regular resultant of #801. Indeed the tame critical
polynomial S_m has square discriminant, so the other factor
has the same discriminant squareclass as G. For the twist 1-X
multiply this character by chi_p(G(1)), since the omitted root
product of 1-y is m/G(1) and m is a square. This reduces the whole
computation to short tame contacts and at most one binary
identity correction. If using L_n rather than p^a for the scaling,
the common p-unit scale multiplies the Hasse sign by its character
raised to the determinant valuation parity. It is neutral on a
locally square determinant.

The **exact norm exponent**, not just its parity, also has no
layer loop. The contribution per orbit is f times
```
(p^ell-delta)d + [(p-1)(a+v+2-delta)+r] S0 - 2(p-1) S1
S0 = (p^v-p^ell)/(p-1)
S1 = J(v)-J(ell),   J(k) = (1-(k+1)p^k+kp^(k+1))/(p-1)^2.
```
These are the geometric sums of p^(j-1) and j p^(j-1) on the
angular suffix. Insert v-a(n-1) for the rational discriminant.
This does not assume the normalized unit is square; an
even valuation with a nonsquare unit is still decisive.

## 2. Both actual cross-layer channels survive simultaneous ramification

Use the exact integer intervals and degree seed in #760. At
59,131,211,179 the complete tame contact counts (with residue
degrees) are 2,2,2,0 and all contact depths are 1. The identity
center is a unit at every one of the four primes. Let the positive
periods P_p be the ones in the replay; P_p/p is coprime to **all**
four marked primes and is a multiple of p-1. The proof of period
is the checked identity X^P_p=1 in the short quotient used for
the regular resultant (with the X factor removed).

For **any prescribed nonnegative** h_p at the four marked primes,
put D=prod p^h_p and take s=D z. Require
```
s = seed root mod lcm(2, all P_p/p)
z = (seed root)/(D/p^h_p) mod p   at each marked p.
```
All inversions and CRT merges are valid. Thus n=s² has exact
v_p(n)=2 h_p, and its p-free part m is congruent to seed degree
N modulo p and to p^(-2h_p)N modulo P_p/p. Preserve the same
leading two digits and the leading exponent phase needed for
the Frobenius on the short lifts; choose a large enough so all
depth-one contacts and the unit identity are scalar throughout
the wild stack.

Why the regular resultant stays **exactly** the same in F_p
despite the congruence m≡p^(-2h_p)N rather than m≡N modulo
P_p/p: a root alpha of the short H has alpha^m=1 iff alpha^N=1,
so G is unchanged. At a noncontact nonidentity root,
the numerator alpha^m-1 is the inverse Frobenius power of
alpha^N-1. The product over all such roots, with multiplicities,
is already in F_p, hence unchanged. The denominator
(alpha-1)G(alpha) is fixed. At a contact evaluate the quotient
by differentiating X^m-1 once: the numerator becomes
m alpha^(-1), identical by the congruence modulo p. At alpha=1
the geometric quotient is m/G(1), and at zero it is 1/G(0).
The leading coefficient and sign in the reciprocal resultant
are unchanged since m≡N mod p-1 and both are odd. This verifies
C at every such degree; it does not equate individual regular
values that have been Frobenius-permuted.

The scalar stacks leave the full signs and squareclasses exactly
as in the original seed. Each newly inserted wild cyclotomic
factor has norm exponent a multiple of p-1 and unit 1 modulo p
for the normalized weights. The two old odd branches at p=131
and p=211 have the same depths as before. If they are instead
grouped with their wild copies over the same quadratic labels,
every depth is multiplied by p^v≡1 mod 8. Thus the shared odd
valuations and the gap 2 mod 4 survive the grouping. At 131 the
two quadratic labels in Q(sqrt(5)) are equal (direct gap 2,
reflected gap 0). At 211 they are opposite (direct gap 0,
reflected gap 2). The Hasse signs still multiply to (-,+) over
59,131,211 and each of those three discriminants is *locally*
square. The separate 179 unit is always nonsquare, including
when 179 is itself required to divide the degree.

For each fixed vector h there are infinitely many such strict-Q3
degrees, with positive lower relative density in the root
progression. Recur to a smaller open log-phase neighborhood of
the original seed for the four leading bands/second digits,
quadratic exponent parity at 59, and Q3. The neighborhood contains
the seed by strict inequalities. In the compact closure of the
log-time flow, finitely many return translates cover the closure;
this gives bounded gaps to fixed-width return intervals, without
an independence assertion about four logarithms. Each sufficiently
late interval contains the progression roots in a fixed positive
proportion, and then every a is large enough for the scalar
hypotheses. The bound on when this starts can depend on h.

The replay certifies two explicit 480627-bit degrees beyond the
old tame seed, with valuation vectors (2,4,6,0) and
(146,250,422,8) in the order (59,131,211,179). Their unsigned
big-endian SHA-256 hashes are
`616321fc1b1f0ffda1d68685127ea492f4d184cc62f8aa565fb0bcea8b679b90`
and
`4df3bc4981acfb92b4443eba532828730d3e856c694cac94bfe20304acf4527d`.
The **rational discriminant** normalized residues are
(29,77,65,176), distinguishing these from the cleared critical
products and other square-scaled residues in #760. The first
three are squares and 176 mod 179 is not.

## Checks and boundary

```sh
python3 Yamamura/Research/check_paired_wild_witt.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The exact checker uses Python/FLINT for the short modular
quotients, independent Teichmüller evaluation and three exact
integer degrees. It compares 52,224 finite odd-place invariants
from the uncompressed layer model and the compressed forms, and
5,040 direct layer exponent sums, 448 binary anomaly comparisons,
15 literal full weighted Gram pairs, and two more exact wild-orbit
Gram pairs (3025 at p=11, and the deep identity control 847 at 11).
The last degree is not a square; it checks the local identity
transfer, not the odd-square conjecture. Python 3.12.16 / FLINT 0.9.0
took 58.92 s and 30,680 KiB peak RSS. These include synthetic angular
order two at unequal scalar and angular phases; the synthetic
controls do not assert that every deep phase is realized by F_n.
Lean checks the pairing calculation of the explicit isotropic
span, opposite-pair cancellation, threshold parity and Euler
signs and the arithmetic-geometric moment formula. Lean/Mathlib
4.36.0 ordinary verifier passes (4196 jobs, two kernel replays);
all eight repository tests pass. Targeted cache replay reused 918
already decompressed artifacts; one fetched entry was unavailable,
but the local rebuild and kernel replays succeeded. The unramified
trace, ramified squareclass/Witt transfer,
CRT inflation and log recurrence are paper proofs, not claimed
kernel-checked.

The all-depth reduction shows precisely what degree primes can
contribute and excludes a strategy that forbids both compensating
channels merely because the primes divide the degree. It does
**not** show that the three marked sites exhaust the collision
support or that the auxiliary binary Witts vanish everywhere.
To close the conjecture one still needs a prime chosen for an
arbitrary prescribed degree, or an incompatibility over the full
support including above-degree primes. In particular the remaining
relative-sign contributions come from the tame angular data, odd
angular orders with odd scalar-prefix length, or a singular identity
fibre; the even-angular anomaly above is not a new relative sign. The separate p=179 witness
in these constructed examples is not such a universal selector.

## 3. An arbitrarily large extra degree prime can be forced either way

The same strict-Q3 pattern can be arranged with precisely one
unbounded prime in the square root, and its local squareclass
can be prescribed as either square or nonsquare. The other
prime factors of the degree are fixed. This is stronger than
allowing an arbitrary composite root progression, but does not
claim that all the fixed degree primes are locally square.

In the earlier CRT let T=lcm(2,all P_p/p), K be the seed root
residue, and set
```
D0=gcd(T,K)=3*5*7*13*29
D=D0*59*131*211=64555970115
m=D^2=4167473277488773113225.
```
We want the root to be D z with z prime. The target congruence
Dz=K mod T reduces by D0; both D/D0 and K/D0 are units modulo
T/D0. Append the earlier local congruences for z modulo each
of 59,131,211,179, retaining exact exponent two at the first
three and no division at 179. The resulting progression is
reduced, and its modulus is prime to 1049 (exact certificate
in the checker). The same log-phase return intervals apply;
they have fixed proportional width and need no added p-clock
for the unbounded new prime.

Let R=Res(S_m,F_m-1), a fixed positive rational number. It is
nonzero: the nonzero roots of F_m-1 have modulus greater than
one by the strict coefficient ratios of its quotient by X,
and the stationary roots pair by complex conjugation.
For every sufficiently large prime z not dividing its numerator
or denominator, n=m z² has maximal denominator exponent two at
z. On a tame center y the normalized weight z² F_n reduces to
(F_m-1)(y^(z²)), including at y=1. There are no nonidentity
contacts when z does not divide R, and identity is regular
apart from finitely many z dividing the numerator of F_m(1)-1.
So its wild stack adds only square factors. The resulting
full local determinant has even valuation and character exactly
(R/z), since m itself is square. This uses the actual constant
one at degree n, not a change of the target polynomial;
the constant drops only in this particular normalization.

At ell=1049 the constant-zero polynomial for m has a
nonzero unique leading contact -2 (order 131), since its
leading band is 2. The exact normalized coefficient evaluated
at its Teichmüller lift modulo ell² is ell*806, so the depth is
one. Every other center is regular and ell does not divide m.
Consequently the valuation of R is 1-7(m-1), **odd**. This check
does not factor the enormous rational norm. It makes the
quadratic character of R independent of the fixed progression:
fix any compatible unit lift modulo 4 and all the primes
dividing the squareclass of R other than 1049. Then choose a
square or nonsquare residue modulo 1049 to select either sign,
by quadratic reciprocity. The modulus is finite even without
computing the other prime factors of R.

The prime number theorem in this one fixed progression supplies
z in each sufficiently late return interval. At both choices,
59,131,211 still have the original locally square Hasse
profile and 179 is still an independent nonsquare witness.
The unbounded degree prime z can add evidence, but need not.
