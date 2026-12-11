# Complete septimal squareclasses and a sharp coverage limit in Q3

Refs #1 (scope comment 7584905838), #202, #535, #536, #566 and #569.
No changes to the fixed target, result, graph, route or verifier.

## Exact theorem, including 7-ramified degrees

Write an odd square as N=m·7^J with 7∤m, and let
e=floor(log_7 m), b=floor(m/7^e). Thus m is an odd square and
J is even. The local discriminant is nonsquare over Q_7 if and
only if its row below is met:

| leading band b | condition on m for nonsquareness over Q_7 |
|---|---|
| 1, 6 | never |
| 2, 4 | 3 divides m |
| 3 | m modulo 48 is 25 or 33 |
| 5 | m modulo 2400 belongs to the list below |

The Band-5 list is:

    25,129,169,289,409,481,489,625,729,769,825,841,1009,1081,1161,
    1201,1209,1225,1249,1441,1521,1561,1609,1641,1681,1689,1801,1825,
    1849,1969,2001,2025,2041,2049,2089,2121,2161,2361.

For example, 7 proves the rational discriminant nonsquare for
every degree 25·49^t, t≥0. At degree 14,161=119² (strict Q3),
the test is positive despite ramification. At strict-Q3
12,321=111², 7 is a local square, not a rational counterexample.

### No nonidentity singular tame orbit

Write h_b=Σ_{i=1}^b X^i/i over F_7. After removing X and a
nonzero leading scalar, the factorizations and root orders are:

| b | monic part | orders of the nonzero roots counted here |
|---|---|---|
| 1 | 1 | none |
| 2 | X+2 | 6 |
| 3 | X²−2X+3 | 48 |
| 4 | (X−3)(X+1)² | 6, 2 |
| 5 | X⁴+3X³−3X²−X−2 | 2400 |
| 6 | (X−1)(X+2)²(X−3)² | 1, 6 |

For b=3,5 it suffices that X^24=-1 or X^1200=-1 respectively
modulo the corresponding monic polynomial. This in particular
forces even order in the algebraic closure; the displayed
exact orders are independently checked by power tests. The
order 48 cannot occur in a reducible quadratic quotient of F_7;
likewise a degree smaller than four supplies no order divisible by
25, so the order-2400 element certifies the quartic is irreducible. Since m is odd, no nonidentity m-th root
annihilates h_b. Consequently all factors with nontrivial
tame conductor are 7-adic units, even in the ramified part.
For d>1 with d|m, mixed conductor 7^j d reduces to the primitive
d-th roots with multiplicity φ(7^j), divisible by 6 for j>0,
so its unit residue is 1. This step uses q∤m, not any
assumption that the unramified orbit splits in F_7.

### The pure packet contributes an even valuation

The Eswarathasan–Levine positive-valuation harmonic set J_7
is exactly the following 13 indices:

    6,42,48,295,299,337,341,2096,2390,14675,16731,16735,102728.

See [p-Integral harmonic sums](https://www.sciencedirect.com/science/article/pii/0012365X90902349)
and [Carofiglio–Filpo–Gambini, p-adic valuation of harmonic sums](https://iris.uniroma1.it/retrieve/8c97eafb-ec3d-49ee-b28a-df20e5049fff/Carofiglio_p-adic%20valuation_2023pp.pdf).
Independently, the replay tests every child of 0 and of each
positive node, using H_n=H_floor(n/7)/7 plus a 7-integral term.
Positive valuation requires a positive-valuation parent unless
the parent is 0. The search closes after 97 children; it
does not impose an assumed bound on any future child.
None of these indices is an odd square.

With A=7^(e+J) F_N and J≥2, the difference
7^J F_N(1)−H_m is in 7 Z_7. It follows that
V=v_7(A(1))=e+v_7(H_m)≤e. By the sharp pure-packet formula
of #569, each pure exponent is φ(7^j)V, with angular unit 1.
Thus the entire valuation is even and, explicitly,

    v_7(disc(F_N))=J−(e+J)(N−1)+(7^J−1)V.

For J=0 there is no pure term and the formula uses V=0 by
convention. The rational normalization contributes a square
unit, since N is an odd square and N−1 is even. The
quadratic character is precisely that of Res(G_m,h_b) in
F_7, where G_m=(X^m−1)/(X−1).

### The character table

A scalar in h_b gives an even power and does not affect its
character. The factor X has resultant 1. For b=2 and b=4
the order-six root contributes G_m(r), which equals 1 if
3 does not divide m, and is 3 or 6 respectively otherwise.
The order-two root contributes 1. For b=6 the order-six
factors are squared; the root 1 gives m, a nonzero square.
For b=3,5 the value is the small field norm of
(r^m−1)/(r−1), with m taken modulo 48 or 2400.
The finite table is computed both by Euclidean resultant
and by independent finite-field exponentiation of that
quotient. This accounts for every possible odd square m.

## Sharp witness coverage on dyadic Q3 blocks

At fixed band b, among all odd square roots in an interval
[A,B) contained in the band, the number of 7 certificates is

    (B−A)d_b/2 + O(log(2+B)),

where (d_1,...,d_6)=(0,1/3,1/2,1/3,77/150,0).
For b=5 the numerator is 308 of the 600 odd residue classes
of the root modulo 1200, not 38/88 (the square classes have
different multiplicities). For b=3, within each of the classes 3∣t and 3∤t, exactly
half the odd roots t give the negative square type modulo 48.

Indeed, write s=7^a t with 7∤t. Removing 7^a preserves
the leading band. Within [A/7^a,B/7^a), the residue
condition on the odd root t has modulus 1200, coprime
to 7. Counting those t not divisible by 7 multiplies
the main term by 6/7. Summing the geometric weights
7^(-a) recovers the factor 1; the errors sum to O(log B).
A Q3 dyadic root interval meets only a bounded number
of septimal bands, so its limiting coverage is bounded
above by max_b d_b=77/150.

The lower endpoint 3·2^k/2 of the Q3 degree interval has
dense logarithmic phase modulo log 7, since log_7 2 is
irrational. Infinitely many whole Q3 intervals lie in
Band 1, and infinitely many lie in Band 5: use normalized
lower endpoints respectively in (1,12/7) and (5,36/7),
then multiply by the interval ratio 7/6. Consequently the
liminf and limsup of the 7-witness fractions on successive
Q3 dyadic intervals are exactly 0 and 77/150. On the
Band-1 intervals, none of 2,3,5,7 can witness: the dyadic
Q3 square residue for F_N follows from the same normalized
mod-8 calculation as #566 (the added constant vanishes
mod 8), and #569 excludes 3 and 5.

## Replay and boundary

    python3 Yamamura/Research/check_septimal_selector.py
    lake env lean Yamamura/Research/SeptimalSquareSelector.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The Lean module verifies the polynomial identities,
the two critical power residues as arbitrary characteristic-seven
ring identities, and the weighted Band-5 count. The
harmonic tree and table are independently exactly checked;
the local-field and density assembly above are written
proofs, not linked Lean endpoints. This rules out a fixed
small-prime strategy for some whole blocks; it does not
provide the needed degree-adaptive prime for those blocks
or resolve the rational conjecture.

## Lean verification status

`Yamamura.Research.SeptimalSquareSelector` compiles under Lean 4.36 and is kernel-checked: the leading harmonic identities in characteristic 7, the half-order residue identities for bands 3 and 5, and the exact weighted count behind the 77/150 root-density. Registered as graph node `septimal-square-selector-input`. The local-square classification assembly and the density analysis remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.SeptimalSquareSelector` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).
