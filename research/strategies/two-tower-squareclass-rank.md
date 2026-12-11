# Positive squareclass rank of the two actual prime-power conductor blocks

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7589090604)),
#283, #312, #320, #412, #576 and #580. The fixed target, result, graph,
workflow and verifier are unchanged.

## Statements

Fix an odd square \(A\), set \(n=Aq^2\) with \(q\) prime and \(q\nmid A\), and
write \(R_d=\operatorname{Res}(\Phi_d,LF_n)\), \(L=\mathrm{lcm}(1,\ldots,n)\).
Define the **actual** conductor packets
\[
 U_0=\prod_{d\mid A,\ d>1}R_d,\qquad
 U_1=\prod_{d\mid A}R_{dq},\qquad
 U_2=\prod_{d\mid A}R_{dq^2}.
\]
The empty packet \(U_0\) for \(A=1\) is 1. The three packets exhaust the
geometric discriminant resultant.

With prime-root logarithmic weight \((\log q)/q\), for density one of the
roots the two classes \(U_1,U_2\) are linearly independent in
\(\mathbb Q^\times/\mathbb Q^{\times2}\) **modulo** the class of \(U_0\).
One may also quotient by any fixed finite list of rational squareclasses,
chosen before taking the limit. In particular, for \(A>1\) the three
unquotiented classes have rank 3 for logarithmic density one. This
establishes noncancellation of any nonempty selection of these three
blocks, not just nonsquareness of their total. It is also valid for the
relative logarithmic measure on Q3, and in Q3-block Cesàro mean.

For \(A=1\) the actual rational-prime parity matrix of \((R_q,R_{q^2})\)
has two linearly independent rows at primes **above \(n^{1/6}\)** for
logarithmic density one (and Q3-block Cesàro density one); for at least
**62%** in limiting lower Q3 logarithmic and block Cesàro proportion,
both rows can be taken above \(n^{1/5}\). The rows are distinct, and at
least one is genuinely odd in the full discriminant. This is not a claim
that both are odd in the full discriminant or that each is exclusive to
one conductor. For fixed \(A>1\), the same sixth-root scale statement
holds for the two q-containing packets, not for transfer of those rows
through \(U_0\).

## Four exact angular signatures

Use the infinite detectors of #580: for each prime
\(\ell\equiv1\bmod 4\), take a prime \(p\equiv3\bmod4\) dividing
\((2^\ell+1)/3\). Set \(a=-2\) in \(\mathbf F_p\); its order is \(\ell\).
Discard the finitely many \(\ell\mid A\), and put \(b=a^A\), again of order
\(\ell\). For any \(q\nmid\ell\), the two q-packet signatures under leading
Band 2 are exactly
\[
 c_1(q)=\chi_p\left(\frac{b^q-1}{b-1}\right),\qquad
 c_2(q)=\chi_p\left(\frac{b^{q^2}-1}{b^q-1}\right).
\]
The base packet has the constant signature
\(c_0(p)=\chi_p(S_A(a))\), where \(S_m(a)=(a^m-1)/(a-1)\).
All three values are units. Indeed,
\(\prod_{d\mid A}\Phi_{dq^j}(X)=\Phi_{q^j}(X^A)\), because roots of
\(\Phi_{q^j}(X^A)\) have primitive order \(d q^j\) for \(d\mid A\);
the identity is integral and unchanged by reduction. The \(U_0\)
polynomial is \(S_A(X)\). Each is monic with even degree and
constant term 1. If \(p^e\le n<p^{e+1}\) at Band 2, then
\(p^eF_n\) reduces to \(X^{p^e}+\frac12X^{2p^e}\).
Frobenius permutes roots with multiplicity, so testing against each
monic packet gives its value at \(-2\) times a scalar of even degree
(the monomial root product is 1). The factor from the unit
\(L/p^e\) is also of even degree. This computes the actual integer
packets, not values of \(F_A\) in place of \(F_n\).

Under \(q\mapsto -q\bmod\ell\), the ratios of the two expressions to
their original values are \(-b^{-q}\) and \(-b^q\), respectively.
Both have character \(-1\) because \(b\) has odd order and
\(p\equiv3\bmod4\). Moreover \(c_1c_2=\chi_p((b^{q^2}-1)/(b-1))\);
if \(i^2=-1\bmod\ell\), the substitution \(q\mapsto iq\) flips this
product character. Thus on each four-cycle of multiplication by
\(i\) all four ordered sign pairs occur once: the adjacent points
have opposite product sign and the opposite points flip both signs.
In particular the pair frequencies among reduced root classes mod
\(\ell\) are exactly \(1/4\), for each fixed allowable \(A,\ell\).
No pseudorandom character assumption enters.

## From fixed-sign probes to rank in the quotient

Give each detector prime a finite color consisting of its constant
\(U_0\) signature and its Legendre signatures on the chosen fixed
rational list. Primes at which an entry is not a unit can be discarded
from the list of probes. Some color still has a divergent sum of Band-2
frequencies, because the pool of #580 has total frequency at least a
constant times \(\sum_{\ell\equiv1\bmod4}\ell^{-1}\).
The finite-bank second moment of #580 now applies separately to each
of the four signatures within this subbank: the per-probe class
frequency is \(1/4\); two probe phases in continuous \(\log q\) are
independent by irrational ratio \(\log p/\log p'\), and root-class
conditions are independent by CRT moduli \(\ell,\ell'\).
The shift \(\log A\) in the phase does not change independence.
PNT in the fixed root moduli and partial summation justify the
logarithmic counting, with the finite bank kept fixed before the limit.
A union bound over four signatures then shows that for logarithmic
almost every \(q\), all four signatures occur on probes of that one
color. There is no use of joint equidistribution with the dyadic phase.

Any hypothetical square relation involving \(U_1\) or \(U_2\) and
classes from \(U_0\) and the fixed rational list would require its
character to be \(+1\) at all these probes. For each fixed choice of
coefficients of the base entries, its base sign is constant across
the probes. Varying the pair \((c_1,c_2)\) rules out every nontrivial
tower coefficient. This proves rank 2 in the stated quotient.
For \(A>1\), \(M=S_A(-2)=(2^A+1)/3\equiv3\bmod8\) is nonsquare
and has a nonprincipal quadratic character. The fixed-progression
PNT gives a negative prime \(p\in(n/3,n/2)\) for all sufficiently
large \(n\), at which the same Band-2 calculation shows \(U_0\) nonsquare
(compare the fixed low-conductor consequence in #283). Hence rank
3 follows in the unquotiented squareclass group. This last proof
only needs \(A\) to be a fixed odd integer greater than 1.

Taking the chosen rational list to contain any fixed finite set of
rational primes means rank 2 modulo \(U_0\) persists after projecting
away those valuation rows. This differs from a polynomially growing
cutoff; the finite-color argument alone does not justify growing
the rational list as \(q\) grows.

## Two large independent rows, with precise limits

The budget in #580 in fact bounds small odd valuations in **either**
q-packet separately with no additional charge. For \(p<q\), an
odd valuation of one packet forces an odd norm residue degree \(d\)
in an irreducible conductor factor containing \(q\); still true
when \(p\mid A\) because the prime-to-\(p\) part of that conductor
contains \(q\). Any relevant Frobenius orbit vanishes on the reduced
leading-band polynomial after removing its monomial, so
\(d\le b_p-1\). Taking \(h=\operatorname{ord}_{q}(p)\mid d\) gives
\(q\mid\Phi_h(p)\) for an odd \(h\le b_p-1\). This does not
require the parity of the two packets to differ at \(p\). One
incidence product covers both types of exception, even an odd common
row. Up to \(p\le n^{1/6}\) its logarithmic mass is
\(O(X^{3/7}\log X)\) in degree windows \([X,2X]\), negligible for any
fixed \(A\), by the two-range bound of #580. Up to \(p\le n^{1/5}\) the
global Q3 budget for \(A=1\) caps the exceptional fraction by
\[
 \frac{2}{\pi^2}\left(\frac13+
 \frac{\sqrt{7/4}}{9(\sqrt{7/4}-\sqrt{3/2})}\right)+o(1)<0.38 .
\]
Intersect these with the corresponding density-one rank statement.
For the fifth-root scale that rank statement is only logarithmic
and block-Cesàro; the per-block upper bound on small rows does not
justify a fifth-root rank assertion in *every* block. Once both
columns have zero odd parity below the cutoff, their rank two gives
two distinct rows above it with nonzero determinant; at least one
row has odd sum in the two columns. For \(A=1\) this is the parity
of the full discriminant; for \(A>1\) the base row can still affect
the sum. The fact that rank survives modulo \(U_0\) globally does
not by itself rule out cancellation by the *truncated* large-prime
part of \(U_0\).

**Remaining pointwise obstacle.** None of the logarithmic density-one
statements imply that a prescribed exceptional \(q\) has even one
successful probe. The desired pointwise rank criterion would need
a variable probe realizing a missing joint signature, or a separate
noncancellation proof not relying on the averaging. An actual
cancellation at a single prime is compatible with rank two.

## An explicit rank-three family and one square-root-scale certificate

Take \(A=9\), and the two probes \(p=59\) and \(p'=227\) of orders
29 and 113 for \(-2\). At dyadic index \(k=24\), both probes put the
entire Q3 interval in Band 2, at heights 4 and 3 respectively:
\(4p^e<3\cdot2^{24}\) and \(7\cdot2^{24}<12p^e\) in both cases.
The common condition is open in the two logarithmic phases. As in
#573, take a neighborhood of zero in their compact orbit-closure
group such that adding the phase at \(k=24\) stays in this open set.
Returns to this neighborhood are syndetic (a finite translate cover
by the positive dense orbit suffices), giving recurring whole Q3
blocks with bounded gaps in the dyadic index. No rational independence
of the three underlying logarithms is required.

For prime \(q\equiv1709\bmod3277=29\cdot113\), the two fixed probes
respectively give triples \((+,-,+)\), \((+,+,-)\). This follows
from the exact residues \(q\equiv27\bmod29\) and \(q\equiv14\bmod113\).
Thus both towers are provably independent modulo the base for **every**
prime in that progression in these blocks. The q-free packet itself
is eventually nonsquare by the fixed nonprincipal character of 171
in Band 2 as above. There are infinitely many returning blocks, and each sufficiently
large one contains \(\gg\sqrt{2^k}/\log 2^k\) members by the fixed-progression
PNT. This is a pointwise theorem on an explicitly specified family,
not a density argument about each member.

At the concrete strict-Q3 degree \(n=9\cdot1709^2=26,286,129=5127^2\),
the extra Band-2 prime \(p_0=8,762,051\) gives \((-, -, +)\), so
the three actual packet classes have rank three without an asymptotic
claim. The exact finite audit goes further:

* For each prime \(p\le5127\), check the leading-band bound and the
  parity of \(\operatorname{ord}_{1709}(p)\) for the two q-towers.
  Three residual cases are left by order and degree screening. In each,
  a binary geometric sum for \(\Phi_{q^j}(X^9)\) modulo \(H_b/X\)
  has unit gcd. At \(p=1709\) the special reduction is a power of
  \(X^9-1\), whose gcd with \(H_b/X\) is also a unit. Hence neither q
  packet has any odd row at or below 5127.
* Audit \(U_0\) by summing the relevant denominator layers modulo
  \(p^t\) on the nine cyclic coordinates, then taking the exact
  resultant modulo \(p^t\). The only nonunit normalized base row in
  the range is \(p=19\), with valuation 2 (residue 2166 mod \(19^3\)).
  An independent multiplication determinant checks this row and the
  two small character probes.

Thus all parity rows at \(p\le5127\) vanish, and the three independent
squareclasses imply **three distinct primes above \(\sqrt n\) with
linearly independent parity rows**. At least one of these rows is odd
in the actual full discriminant: if all had even row sum, their span
would be contained in a plane. No such prime is located, and no
above-degree claim is made. The exact finite result is for a single
degree; the square-root cutoff is not asserted on the whole
progression.

## Reproduction

    python3 Yamamura/Research/check_two_tower_squareclass_rank.py
    lake env lean Yamamura/Research/TwoTowerSquareclassRank.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The replay checks 2,232 pairings, 42 exact conductor product identities,
12 actual packet folds, four exact rank-two examples at
\(q=5,7,11,13\), three smaller rank-three examples, and the square-root
cutoff certificate. The Lean module checks the geometric ratio,
the joint-sign symmetries, their quotient-rank consequence and the
valuation-row combinatorics. The analytic, cyclotomic norm and
large-prime assemblies are separate paper arguments, not a Lean
endpoint.

## Lean verification status

`Yamamura.Research.TwoTowerSquareclassRank` compiles under Lean 4.36 and is kernel-checked: geometric ratios and inversion, four-sign coverage on root-residue cycles, rank modulo a fixed base signature, parity-row extraction, and anchor arithmetic. Registered as graph node `two-tower-squareclass-rank-input`. The density and full arithmetic assembly remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.TwoTowerSquareclassRank` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (5,686 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).
