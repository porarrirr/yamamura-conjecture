# A half-tower inversion law for actual signed quadratic content

Refs #1, #474/#476 (primitive square descent), #477 (first band),
#480 (general finite-field computation), #659/#661 (ramified and dyadic
marks). The difference here is an all-depth analytic rule for higher
bands, including equal negative labels and additional content constraints
in the 2-inert case. This does not give a universal nonsquare witness.

Let q>3 be an odd prime, n=q^(2a)=s² with s=q^a, and E the quadratic
subfield of Q(zeta_q). Take the actual push T of L_n F_n over all its
nonidentity conductors to E. Let p≠q be an odd prime splitting in E, let
P=p^e≤n be its largest power, and b=floor(n/P). Write
```
K(X)=sum_(j=1)^b X^(j-1)/j in F_p[X].
r=(q-1)/2,   k=(s+1)/2.
```
Multiplicities of roots of K are retained throughout this argument.

## Criterion with Frobenius transport

Partition the root multiset into Frobenius-stable multisets J and I,
such that raising to s permutes J and maps I onto inverse(I), and
1 is not in I. It suffices that for each irreducible factor of K the
s-power is a conjugate of its root or of the inverse root: include a
whole factor in J if the first option works, otherwise in I. The more
general multiset formulation allows distinct irreducible factors to
be exchanged, with multiplicities. All the torsion values are units:
the s-power acts invertibly on the orders of the root multisets
(its square permutes each multiset), hence no nonidentity q-power
root is in them.

Let A_I be the product of roots in I, and M=|I|. Then A_I is in F_p^×
and A_I^(s+1)=1. In the imaginary case q≡3 mod4 the two reductions of
T both have the squareclass of
```
                             ((-1)^M / A_I)^k.
```
In the real case q≡1 mod4 both reductions are squares under the same
criterion. In particular, for q≡3 mod4 and odd a, k is even, so the
two reductions are squares. For q≡3 mod4 and even a, k is odd; with
the sufficient factorwise condition the word is −1 precisely when
the total multiplicity of inverted odd-order roots is odd. In that
case it is a nonsquare at p≡3 mod4, and also a square at p≡1 mod4.
One does not obtain an ordinary discriminant witness from two equal
negative signs.

### Proof in the actual cyclotomic product

Modulo p, L_n F_n reduces to the p-unit L_n/P times X^P K(X^P).
The p-Frobenius twist does not change the two embeddings of E
since p splits. The relative norm of the monomial is 1: on each
q-primary level the square subgroup has a multiplier u with
u≠1 mod q (q>3), forcing the sum of its exponent labels to be zero
modulo the conductor. Scalar clearing and leading coefficients enter
with exponent (n−1)/2, which is even. For an irreducible label put
Q_+(Y)=product_(h square mod q)(Y−zeta_q^h), and let Q_− have the
other exponents. The q-power fibres at each level collapse exactly:
the product of all linear factors X−zeta_(q^j)^h above one base
root is X^(q^(j−1))−zeta_q^h. Thus up to squares the two actual
norm words are
```
      product_(alpha root of K) product_(i=0)^(2a−1)
                                      Q_±(alpha^(q^i)).
```
The parity of the sign from switching the linear resultant arguments
is even, since there are 2a levels.

Pair the two halves. The J part is a square by permutation.
For each i in the first half, the I values in the other half
are exactly the inverses of the first-half values, as a multiset.
The reverse-label identity is
```
Q_L(Y^-1)=(-1)^r Y^-r Q_(iota L)(Y),
```
where inversion iota flips the label for q≡3 mod4, and preserves
it for q≡1 mod4. This follows from the reciprocal linear factors
and the same vanishing exponent sum. In the real case r is even
and each paired product is already a square, with invariant square
root. In the imaginary case multiply across i, using Q_+Q_−=Phi_q.
The product of Phi_q(alpha^(q^i)) telescopes to
(alpha^s−1)/(alpha−1); these denominators are units because alpha≠1
and its order is prime to q. On multiplying across I the ratio is
(-1)^M/A_I. The remaining monomial exponent is
r sum_i q^i=(s−1)/2, and the remaining sign is
(-1)^(a r M), giving the displayed word. All square factors used
above are defined over the residue field after taking the complete
Frobenius-stable product; no descent of an arbitrary extension
square is being assumed.

An extra restriction on negative terms: for q≡3 mod4, a even and an
inverted odd-degree irreducible factor, every odd prime divisor
ell of its root order must be 1 mod4. Indeed s is a square modulo
ell, and s≡−p^j modulo the root order. Since the p-action on that
orbit has odd order, p is a square in the subgroup it generates.
Consequently −1 must be a square modulo ell. This rules out many
apparently possible negative inversion words even when the polynomial
has multiple irreducible factors.

## Forced content characters and real examples

For imaginary q and strict Q3, let g be the positive content and
suppose the full discriminant is square. By #476,
T=sign*g*beta², sign=±1, and the dyadic condition gives
sign*g≡3 mod4. Thus for a split p satisfying the criterion,
```
              (p/g) = (-1/p) × (word/p).
```
This follows from quadratic reciprocity, removing the unknown global
sign. A higher-band positive label at p≡3 mod4 therefore adds a
negative Jacobi mark. A higher-band negative label flips the
condition, rather than producing an unconditional witness.

* At p=3, for q≡11 mod24, both admissible bands meet the criterion:
  b=1 has no root and b=2 has only alpha=1. Here 3 splits in E.
  Thus (3/g)=−1 in the previously untreated 2-inert q≡11 mod24
  case, in addition to the real-quadratic mark (q/g)=−1 already
  in #476. There is no inferred (2/g) constraint in this case.
* At p=5 and q>5, all nonzero leading-band roots have orders dividing
  2,4,6: for b=2 the root is −2; for b=3 the roots are −1 and −1/2;
  for b=4 the factors are (X−1)(X²−X+1), up to a scalar. Since s
  is prime to 6, the criterion applies if 5 splits in E. No q-torsion
  is singular at 5 even if it is inert; at a split 5 the two labels
  are square and (5/g)=+1.
* At p=11 in band 2 or 3, the nonidentity root has order 5 (9 or 3,
  respectively); band 3 also has the root 1. Thus when s≡−1 mod5,
  q≡3 mod4 and a even, the two actual labels are both nonsquare
  whenever 11 splits. Actual strict-Q3 controls are q=107,a=14
  (band 3), q=127,a=10 (band 2), with no unsqueezed huge degree
  needed. Each anchor gives infinitely many such strict-Q3 exponents
  for its fixed q. Keep a=a0 mod 4 to preserve even a and q^a=-1
  modulo 5. The two fractional parts of 2a log_2 q and 2a log_11 q
  specify the Q3 interval and the auxiliary band, and each anchor
  is in the interior. Simultaneous pigeonhole approximation makes
  (8m log_2 q, 8m log_11 q) arbitrarily close to (0,0) modulo 1
  for arbitrarily large positive m (an exact return, if any, can be
  repeated). No rational independence of logarithms is needed. For the real controls q=229,a=1,p=11 band 3 and
  q=461,a=1,p=43 band 2, the label remains square: treating
  inversion as flipping a real label would give the wrong result.
* At n=83²,p=7, b=2 and the label is square, forcing (7/g)=−1.
  At n=239²,p=11, b=3 and the label is square, forcing (11/g)=−1
  in addition to #661's other three marks. Both rows are actual
  higher bands, not first-band monomial probes.

Two sharper conditional singleton bounds follow. At n=83², if the
squarefree kernel of g consists of one upper order-1 prime p' (so
p'=k n+1 by #660), then p'≡7 mod12: sign=+1 at an E-split prime,
g≡3 mod4, and the 3-mark forces g≡1 mod3. Thus k≡6 mod12. The
new 7-mark requires p' a nonzero square modulo 7 as p'≡3 mod4.
Since n≡1 mod7, k=6,18,30 all fail; p'≥42n+1.
At n=239², a singleton upper order-2 prime has p'=kn−1≡5 mod24
by #661, hence k≡6 mod24. The 11-mark requires nonsquare p'
modulo 11 (as p'≡1 mod4). Since n≡9 mod11, k=6,30,54 all
fail; p'≥78n−1, rather than 6n−1. These are necessary bounds for
those profiles only, not unconditional existence or uniqueness of
any content prime and not proof of the conjecture.

## Replay

`python3 Yamamura/Research/check_half_tower_band_characters.py`
compares the criterion to independent Gaussian polynomial and
small-algebra resultant evaluations, and selected direct
unsqueezed products. Then `python3 scripts/verify.py`.
Lean checks reciprocal/telescoping algebra, the band root
identities and finite CRT cuts. The finite-field relative norm
and quadratic-content links are written proofs.

Next goal: prove a genuine incompatibility between these signed
constraints and the *actual* content's available support, or
identify a surviving odd valuation or nonsquare unit for each
prescribed degree. The signed auxiliary constraints do not give
a uniform upper bound on that content.
