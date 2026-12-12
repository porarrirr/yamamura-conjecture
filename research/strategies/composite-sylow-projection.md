# Composite-conductor angular projection: remove even and ramified sectors

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7655183885).
Refs #804/#812 (prime-power packet words), #759 (mixed involution),
#797 (actual order-21 angular tests), and #817 (exact collision
cuts and canonical contact). Exploration: no change to Target,
Result, graph, route, toolchain, workflow or verifier.

**New pointwise selector, conditional on a nonzero word.**
For every odd conductor d dividing an actual strict-Q3 degree,
average the cyclotomic-unit word over representatives of the
2-part modulo inversion. The projection to a nontrivial odd
character kills every ramified place and every even residue
degree, including mixed involutions. If the odd part of the unit
group is cyclic and the character is primitive, only
**completely split primes** can survive, even at a composite
conductor. This proves existence of a fully split prime with an
odd ideal depth outside a checked set when the checked
projected word is nonzero. No uniform nonzero seed is asserted.

## 1. The section average

Let n be strict Q3, A=L_n F_n, d>1 odd dividing n, K=Q(z) for
z of order d. Let G=(Z/d)^× = G₂ × H, with G₂ the 2-Sylow
subgroup and H its odd part. Choose a set S of representatives
for G₂/{+1,-1}. For each unit b mod d let
U_b(z)=(1-z^b)/(1-z), an algebraic unit. At a prime ideal P
of odd residue characteristic write ell_P(b) in F₂ for its
quadratic character bit at U_b(z). Put

~~~text
w_P(h) = sum_(s in S) ell_P(s h) in F_2       (h in H).
~~~

The identities
U_(-b)(z)=-z^(-b) U_b(z) and
U_b(z^(-1))=z^(1-b) U_b(z) hold by elementary division.
Every z-power is a square in its odd-order subgroup. Hence
ell_P(-b)-ell_P(b) is the constant bit chi_P(-1).
Changing S therefore changes w_P by a **constant** independent
of h. Every nontrivial character projection below is independent
of that change. Using the entire G₂ instead of this section
can erase even the split contacts; the quotient by inversion
is essential.

For a nontrivial character psi:H→F̄₂^× project by the finite
sum of w_P(h) psi(h). If H is cyclic of order l, its primitive
component can instead be computed by taking the word indexed
by a generator's powers modulo Phi_l in F₂[X]. Nonzero in
that quotient is equivalent to nonzero at at least one
primitive l-th root, since l is odd. H is cyclic exactly when
the odd parts of the orders phi(q^e), for the distinct prime
powers q^e in d, are pairwise coprime.

## 2. Unramified and ramified local projections

**Unramified p.** The cocycle U_(bp)(z)=U_b(z^p) U_p(z)
has U_p(z)=(1-z)^(p-1) modulo P. Thus ell_P is invariant under
multiplication by p, and by its Frobenius subgroup.

If f=ord_d(p) is odd, p is an element of H and w_P is invariant
under the shift h→hp. Its psi-component is zero unless
psi(p)=1. For a faithful psi this leaves only p=1 mod d.

If f is even, the residue field size is 1 mod 4; hence
ell_P descends across inversion. Write g₂ for the
2-component of p; it is a Frobenius power. If its image in
G₂/{±1} is nonidentity, invariance groups the section average
into orbits of even length, so w_P=0. If that image is identity,
g₂=-1; inversion itself is a Frobenius power. Multiplying
U_b(z) by z^((1-b)/2) gives an inversion-invariant unit in the
index-two residue subfield (the exponent is read modulo d).
This is a square in the residue field, as is the correcting
odd-order monomial. Hence ell_P=0. These arguments treat
the mixed involutions that cannot be replaced by inversion.

**Ramified p dividing d.** Write d=p^a d' with p coprime to d'.
If d'=1, U_b reduces to b modulo P; h has odd multiplicative
order modulo p and so always contributes zero character.
Thus w_P is constant. If d'>1 the residue y of z has order d'
and the unit reduces exactly to U_b(y). The CRT map
G₂(d)/{±1} → G₂(d')/{±1} is surjective with even kernel:
it has kernel of size the 2-part of phi(p^a), since -1 is not
in the kernel before passing to the quotients. Fix one
representative for each lower quotient class. Each fibre of S
has even size, so its common ell contribution cancels. The
ones mapping to the negative of the lower representative
each leave chi_P(-1), independent of h. The entire word w_P
is therefore constant. This argument does not need A to be
a unit at any ramified place, nor does it impose any bound
on the wild contact depths.

Consequently the only nonzero local primitive contributions
are from unramified odd-order Frobenius in ker(psi). In the
cyclic case they are from completely split rational primes.

## 3. Global forced prime and rational isolation

For each fixed b Hilbert reciprocity relates the local quadratic
symbols of (A(z),U_b(z)). At an odd prime ideal the second
entry is a unit, so its bit is ell_P(b) times the integer depth
v_P(A(z)) mod 2. Complex places contribute zero. At 2, write M
for the largest dyadic denominator, lambda=L_n/M odd. Strict Q3
gives
~~~text
A(z) = lambda z^M [1 + 2(z^(-M/2)+z^(M/2))] mod 4.
~~~
The second digit after Teichmüller normalization is
(lambda-1)/2+z^(-M/2)+z^(M/2) in characteristic 2, invariant
under inversion. The unit U_b has inversion-invariant second
digit too, since its inversion formula differs only by a
Teichmüller power of z. By the unramified dyadic Hilbert-unit
trace formula (see #804) the summed exponent counts every
primitive root once, and inverse pairs cancel. Thus after
averaging over S and projecting, the sum of all odd-prime
projected words is zero. The ramified calculation in Section
2 justifies dropping those places *even for composite n and d*.

If the complete checked set of eligible rational primes
through B gives a nonzero projected sum, an eligible prime
above B must supply a nonzero word and hence have an odd
ideal depth. If H is cyclic and the projection primitive,
exclude same-packet and cross-packet contacts using the exact
cuts gcd(W_d,J_d) and gcd(W_d,prod_(e≠d) W_e) from #817.
If neither cut has a prime outside B, that odd depth is a
genuine odd rational discriminant valuation when n is an
odd square. All conditions are essential.

For noncyclic H there is a useful weaker rational criterion.
The selected f is odd and divides the order of ker(psi).
If at that prime the coefficient [T^f]Res(Phi_d,A+T) is a
unit, there is only one orbit of contacts: the first nonzero
coefficient of the pencil has degree exactly the geometric
contact count, and a primitive d root has orbit size f.
Its odd ideal depth then gives odd rational valuation in its
packet. One still has to rule out cross-conductor cancellation.
This is conditional, not a substitute for the exact cuts.

## 4. Actual composite example: three separate rational witnesses

Take n=441 (strict Q3). The full stationary norms are computed
over the integers. At d=21,147,441 both collision gcds equal 1 (including comparison
with *every* other packet).
The original norm and two pencil jets are computed by exact
resultants and Newton forward interpolation at the squarefree
base. For repeated conductor powers r²|d, use a balanced
product of the order-r relative automorphism X→X^(1+d/r)
on the dual jet modulo T², then extract powers of X^r.
Invariance and the relative basis 1,X,...,X^(r-1) justify
this extraction. Reduction uses X^d=1 and
Phi_d(X)=Phi_rad(d)(X^(d/rad(d))) separately in each exponent
class. This mixed-conductor descent reproduces independent
bare integer resultants and the direct smaller-packet jets. The canonical root
modulo W_d is the X-weighted jet divided by the constant-direction
jet, as in #817. It matches the actual Teichmüller roots at the
low primes; the divided digits are also checked by literal
normalized Horner evaluation modulo p².

| d | S | odd generator | eligible primes up to 10^9 | actual primes in that range | primitive projection |
|---:|---|---:|---:|---|---|
| 21 | 1,8 | 4 (order 3) | 4,236,775 | 43, 2,328,691 | X+1 |
| 147 | 1,50 | 4 (order 21) | 605,292 | 828,579,319 | X^10+X^5+X² |
| 441 | 1,197 | 37 (order-21 quotient) | 201,550 | 883, 434,827 | X^11+X^9+X^7+X^6+X^5+X^4+X³ |

All five listed contacts have depth one. At d=21 p=43 the root
is 13, its divided digit is 34, and its word is (0,0,1).
At p=2,328,691 the root is 179397, divided digit 2248066, and
its word is (1,1,1), killed by the primitive projection. At
d=147 p=828,579,319 the root is 676792889, divided digit
85484943; its full word is 0x12206c before projection.
For d=441 the odd group is not cyclic. Use its order-21
quotient from the 49-component, with kernel {1,148,295},
and sum over this kernel in addition to S before projection.
The two roots there are 780 and 344725, with digits 834
and 302978, respectively. Although the quotient theorem
alone would leave residue degree three possible, the internal
gcd being one forces complete splitting of all its contact
primes, so the split census still covers every possible
eligible prime <=10^9.

Thus the cut at 10^9 leaves a nonzero outside projection in
all three packets. Consequently there are **three different
rational primes greater than 10^9**, private respectively to
orders 21,147,441, each of odd full discriminant valuation.
None is identified. The extended replay pushes the bound to
10^10: the three censuses cover 37,919,035, 5,415,880, and
1,805,357 possible primes, respectively, with exactly the same
contact lists and primitive remainders. Thus all three private
odd rational witnesses can in fact be chosen greater than 10^10.
The exact Jacobi symbols of the compressed units over the
isolated cofactor, using its canonical root without a prime
factorization, independently give the same nonzero projections.
This is new composite
packet evidence at an already-known nonsquare degree, not a
claim of first coverage for that degree.

## 5. Infinite mixed degree family

Let n_h=441*43^(2h), h≥1. At p=43 write a=2h+1.
The normalized leading band b=10 is unchanged. In the
441-th tame grid it has the single contact 13 (order 21);
the identity value H_10(1)=11 is a unit. The exact
Teichmüller test at h=0 has divided digit 34. At h≥1 the
surviving two bands have the same exponents and coefficients
after reindexing by 43^(2h), except the earlier constant
43 disappears modulo 43². The root is fixed by 43-powering,
so the divided digit is 33. More explicitly, in
43^(2h+1) F_(n_h) all terms not indexed by a multiple of
43^(2h) have coefficient in 43². Terms indexed by such a
multiple are unchanged by multiplying the argument by any
43^(2h)-th root. Thus all wild copies of the one contact
have depth one, and all other tame fibres are units.
The full normalized valuation is 43^(2h), odd, while the
rational normalization changes it only by an even integer.
So 43 itself remains a rational witness.

At the strict-Q3 anchor h=14, the complete split census
through 10^6 for d=21 checks 6,530 primes and finds only the
43 contact. Hence the projection forces an additional
p>10^6, p=1 mod21 with odd *ideal* depth in d=21.
This result persists on an infinite subsequence of h in the
same tower. Preserve the finite set of first-band phases
at all checked primes other than 43, where the contact
calculation is stable for all h, and preserve strict Q3.
At the anchor all bounds are strict and all maximal
powers have exponent at least two. For the other checked
primes there is no contact, so only first-band data is
needed. Simultaneous rotation of the logs of 43 on the
compact closure of the orbit returns to a small anchored
open neighborhood with bounded gaps; no logarithmic
independence is assumed. The existence and the lower bound
of the additional ideal prime repeat, not necessarily its
value. Rational isolation of the additional prime at all
these infinite degrees is **not** asserted.

## Replay and scope

~~~sh
python3 Yamamura/Research/check_composite_sylow_projection.py
python3 scripts/verify.py
# Longer 10^10 cutoff, with the same finite polynomial checks:
python3 Yamamura/Research/check_composite_sylow_projection.py --bound 10000000000 --skip-tower
~~~

Python 3.12.16, FLINT 0.9.0, SymPy 1.14.0. In addition to the
integer certificates, 873 finite-field orbit controls cover
odd, even, mixed involution, and ramified cases, including a
ramified constant nonzero word and quotient averaging in a
conductor with both prime factors 1 mod 4. The finite signs
and polynomial bit remainders are checked in Lean, as are
the even-fibre and primitive constant/shift identities.
The full number-field Hilbert product, local ramification
group argument, and infinite recurrence are written proofs.

The remaining pointwise obligation is a nonzero projected
seed plus noncancellation for **every** prescribed strict-Q3
odd square. Section 3 gives a degree-adaptive existence
mechanism at actual anchors, but the unknown prime at a
general degree can still be silent, or have compensating
contacts. No final conjecture proof or main merge.
