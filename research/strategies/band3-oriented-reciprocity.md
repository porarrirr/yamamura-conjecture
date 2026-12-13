# Exact orientation of Band-3 cyclotomic reciprocity

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
[#72](https://github.com/porarrirr/yamamura-conjecture/pull/72),
[#780](https://github.com/porarrirr/yamamura-conjecture/pull/780), and
[#899](https://github.com/porarrirr/yamamura-conjecture/pull/899).
This is a restriction on probes of the **actual fixed quadratic root**
of the Band-3 auxiliary factor, not a claim of rational nonsquareness for
all roots.

Let (K=mathbb Q(sqrt{-39})), (alpha=(-3+sqrt{-39})/4),
(S_d(x)=1+cdots+x^{d-1}), and (A_d=Phi_d(alpha)).
For an element (y) integral away from 2, write ((y)_{
m odd})
for the part of its principal ideal away from 2. The quadratic
ideal symbol ((x/(y)_{
m odd})) is the product of the residue
field quadratic symbols, with the exact ideal valuation exponents,
and is zero when the odd supports meet.

**Matched reciprocity.** If (m,n) are coprime positive integers,
then
[
 left(rac{S_m(alpha)}{(S_n(alpha))_{
m odd}}
ight)=1.
]
For a prime (q>11), put (J=(A_{q^2})_{
m odd}) and (V=NJ),
which is the actual upper Band-3 integer resultant. Then every (d>1)
with (q^2
mid d) satisfies ((A_d/J)=1). In general:
[
 left(rac{A_d}{J}
ight)=
 egin{cases}
 (q/11) & d=1,\
 (r/V) & d=q^2r^a,quad r	ext{ prime}, age1,\
 1 & 	ext{all other }d
e q^2.
 end{cases}
]
Here an ordinary Jacobi symbol can be zero; the classification does
not include (d=q^2).

## Reciprocity and Euclidean reduction

At the dyadic prime where (alpha) has valuation (+1),
(alpha/2equiv3mod8) (substitute (2u) into the quadratic).
Therefore (S_j(alpha)equiv3mod8) for (jge3), and
(S_2(alpha)equiv7mod8). At the other dyadic prime,
(2alphaequiv1mod8), so (alpha^{-1}equiv2mod8) and
(S_j(alpha)=alpha^{j-1}S_j(alpha^{-1})). Its squareclass
there is (2^{j-1}cdot7) for (jge3), and (2cdot3) for
(j=2). Both completions are (mathbb Q_2); the explicit
dyadic Hilbert formula gives the same symbol at the two
primes, namely (-1) for two indices at least 3, and
(-1) if one is 2 and the other is odd and at least 3.
Index 1 gives trivial symbols.

The odd ideals of (S_m) and (S_n) are disjoint for coprime
indices: outside 2 the root is integral, and if its residue
is not 1 then simultaneous vanishing would give a nontrivial
order dividing both indices. At residue 1, vanishing of the
two sums would require a prime dividing both indices.
Quadratic Hilbert reciprocity therefore interchanges the two
odd ideal symbols, since the dyadic signs cancel and the
archimedean places are complex. At each odd ideal dividing
(S_n(alpha)), the exact geometric identity gives
(S_m(alpha)equiv S_{mmod n}(alpha)mod(S_n(alpha))_{
m odd}).
Repeated interchange and Euclidean reduction terminate at
index 1 and prove matched reciprocity.

The same argument works for the base (alpha^q), (q>11):
the geometric sums have dyadic squareclasses 1 at the
positive-valuation side and (2^{j-1}) at the other side.
In particular its (q)-th sum (S_q(alpha^q)=A_{q^2})
is a square at both dyadic places. Hence the symbol of this
element against any (A_d) or geometric sum can be
interchanged regardless of the other dyadic classes
(with both symbols zero in the case of common odd support).

## Classification at the upper conductor

If (q
mid d), the matched symbol of (A_{q^2}=S_{q^2}(alpha)/S_q(alpha))
against (S_d(alpha)) is (+1). If (d=qb) with (q
mid b),
factor (S_d(alpha)=S_q(alpha)S_b(alpha^q)). The symbol against
the second factor is (+1) by the base-(alpha^q) result.
Against the first it equals ((q/C_q)), where
(C_q=2^{q-1}N S_q(alpha)) is odd. Indeed
(A_{q^2}equiv qmod(S_q(alpha))_{
m odd}).
Now (C_qequiv5mod8) by the actual Band-3 recurrence, and
(C_qequiv Q(1)^{q-1}=1mod q), with (Q=2X^2+3X+6).
Quadratic reciprocity gives ((q/C_q)=1).
Möbius inversion of the geometric factors gives the result
for every (A_d) with (d>1,q^2
mid d). The case (A_1=alpha-1)
has odd ideal norm 11 and (A_{q^2}equiv q) there, giving
the stated ((q/11)) via interchange.

For (d=q^2b), (b>1,q
mid b), use
(Phi_{q^2b}(alpha)=Phi_b(alpha^{q^2})/Phi_b(alpha^q)).
The denominator is a unit at (J): (alpha^q) has exact
order (q) at every prime of (J); the prime-to-residue-characteristic
part of (b) is prime to (q). Its symbol is (+1) by the
geometric inversion at base (alpha^q). The numerator reduces to
(Phi_b(1)), which is (r) for (b=r^a) and 1 otherwise.
For (d=q^e b), (ege3,q
mid b), use instead
(Phi_{q^e b}(alpha)=Phi_{qb}(alpha^{q^{e-1}})equivPhi_{qb}(1)).
This gives the same classification. All reductions at (J)
use the genuine order (q^2) of (alpha): the excluded
prime (q) is a unit prime because (Q(1)=11).

## Consequence for rational probes

For (d>1) put (C_d=2^{arphi(d)}N A_d), positive and odd
by the two dyadic valuations and the constant and leading terms
of (Phi_d). For every (d>1) with (q^2
mid d),
[
 left(rac{V}{C_d}
ight)
 = left(rac{A_{q^2}}{(overline{A_d})_{
m odd}}
ight).
]
Indeed the square factor (2^{q(q-1)}) in (V/N(A_{q^2}))
does not affect the signs. Norm multiplicativity and conjugation
give the rational Jacobi symbol as the product of the matched
and opposite ideal symbols. This also holds at zero symbols:
a common odd rational prime of the norms must appear in at
least one of the two orientations. The matched factor is
identically (+1) by the classification.

Thus comparing cyclotomic indices in the same orientation is
insufficient to force a negative rational sign. The remaining
factor depends on the **opposite** orientation. In that
orientation (alphaoverlinealpha=3), so when
(overlinealpha^d=1) one has (alpha^d=3^d), not 1 in
general; the Euclidean reduction above cannot be reused.
Even control of this rational Jacobi sign would require a
separate argument to place a witness in the actual Band-3 window.

## An actual obstruction to square upper auxiliaries

All prime factors of (V) split in (K): for an inert prime
a root of order (q^2) in the quadratic residue field would
either lie in the base field or have Frobenius equal to its
inverse, contradicting the root product 3. The excluded small
ramified cases are units as in the Band-3 support argument.
If (V) were square, its odd local ideal valuations would
therefore occur in conjugate pairs. Let (c) be the squarefree
product of the rational primes carrying those pairs. The
(d=1) formula then gives ((22/c)=(q/11)), by pairing the
two residue symbols and using (N(alpha-1)=11/2).
Thus if ((q/11)=-1), a square actual (V) requires an
odd-odd pair at a split prime (p) with ((22/p)=-1), with
both roots of exact order (q^2) modulo (p) and therefore
(3^{q^2}=1mod p). This concerns the auxiliary factor only;
it does not certify the harmonic discriminant or locate a
prime in its usable Band-3 range.

## Exact replay

Run `python3 Yamamura/Research/check_band3_oriented_reciprocity.py`
with Python 3.12.16 and SymPy 1.14.0. For each control the
checker evaluates the ideal symbols without factoring the
large actual auxiliary: writing (2^{q(q-1)}A_{q^2}=u+v(2alpha)),
the checked (gcd(v,V)=1) implies (mathcal O_K/J=mathbb Z/V)
with (2alpha) sent to (-u/v). Indeed (V) annihilates
the additive quotient of size (V), and (1,2alpha)
generate the ring integrally, so that one relation makes
the map from (mathbb Z/V) surjective. A reduced symbol
there is the ordinary Jacobi symbol. Controls include actual
negative opposite signs (e.g. (q=13,d=7)), alongside the
matched +1, and exceptional indices divisible by (q^2).
The replay checks 198 indices across six roots. At q=13,17,19
the two conjugate roots cannot both appear at a prime of J because
the tested linear coefficient is a unit modulo V, and (q/11) is
negative; the exact integer upper norms also replay nonsquare.
The Hilbert reciprocity proof is a written proof, not a Lean
formalization.
