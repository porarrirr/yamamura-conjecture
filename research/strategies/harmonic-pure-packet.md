# One scalar gives every pure ramified layer of the harmonic norm

Refs #1 (scope comment 7584066287), #202, #313, #536, #566 and
#567. This is a pure-packet valuation formula, not a gluing statement
for monic remainders. The target, result, graph, route and verifier
are unchanged.

## Exact pure-layer formula

Let q be an odd prime, q∤m, N=m q^J with J≥1, and let e be the
unique exponent with q^e≤m<q^(e+1). Work over Q_q, with v(q)=1.
Put A(X)=q^(e+J)F_N(X), S=A(1), and V=v(S). This is a finite
nonnegative integer (the coefficients of A are q-integral and
S is a positive rational). For 1≤j≤J, h=J−j+1, and a
primitive q^j-th root z, the exact comparison is

    v(A(z)−S) = e+2h−1+1/(q−1).
    v(A(z))   = min(V, e+2h−1+1/(q−1)).

In particular the q-valuation of the pure resultant is

    w_j = φ(q^j) min(V,e+2h−1) + 1_{V≥e+2h} q^(j−1).

Its angular residue after removing this q-power is literally
1 modulo q, not just a square. Thus the parity of the entire
pure packet is

    min(J, floor(max(V−e,0)/2)) mod 2.

### Proof

For a q-unit i, a multiple c of q, and k≥1, the elementary
reciprocal grouping identity is

    ∑_{0≤t<m q^(k−1)} 1/(i+c t) ≡ m q^(k−1)/i  (mod q^k).

For k=1 each denominator is i modulo q. For the induction group
the new range by t=v+u m q^(k−1), with 0≤u<q. The incremental
denominator shift δ has valuation at least k, and
1/(x+δ)≡1/x−δ/x² mod q^(k+1).
The sum of shifts has valuation at least k+1 since
∑_{u<q}u=q(q−1)/2 and q is odd. Apply the inductive modulus
after summing the q repetitions. No inverse in a field of
characteristic zero is being approximated at a nonunit.

Partition the actual harmonic sum by the q-part of each index.
All exponents with q-part at least q^j vanish in A(z)−S. Write
the remaining contributions at layer ℓ as

    q^(e+ℓ) ∑_{u≤m q^ℓ, q∤u} (z^(q^(J−ℓ)u)−1)/u,
    h≤ℓ≤J.

At ℓ=h+r, fold each residue class modulo q^(r+1). Each class
has m q^(h−1) representatives, so q^h reciprocal grouping
gives a coefficient congruent to m q^(h−1)/i mod q^h.
All layers with r≥1 have valuation at least e+2h.
At r=0, ξ=z^(q^(j−1)) is primitive of order q. The first layer
modulo q^(e+2h) is q^(e+2h−1) m ∑_{i=1}^{q−1}(ξ^i−1)/i.
With π=ξ−1, the sum is (q−1)π modulo π² by the binomial
expansion. The coefficient m(q−1) is a unit and v(π)=1/(q−1).
It cannot cancel against S, whose valuation is integral, or
any later layer. This proves both valuations.

When V<e+2h, A(z)/q^V is a local unit with residue S/q^V.
Otherwise remove q^(e+2h−1)π; the remaining local unit has
residue −m. The extension Q_q(z)/Q_q is totally ramified of
degree φ(q^j). A unit's norm reduces to its residue raised to
that degree, hence to 1. The exact norm of π is q^(q^(j−1)),
by Φ_q(1)=q and relative degree q^(j−1). This proves the
angular claim and the displayed w_j. The contribution
q^(j−1) is odd exactly on the active indices 2h≤V−e,
and the other term is even. Counting gives the packet formula.

## Consequence for actual square degrees

Assume m is an odd square and J is even. Set b=floor(m/q^e) and
G_m=(X^m−1)/(X−1). Let
    T = Res(G_m, ∑_{i=1}^b X^i/i) in F_q.
Assume T≠0: this is exactly the absence of a singular nonidentity
tame root. Indeed the reduction of A is the q^(e+J)-th power
of that leading digit polynomial, and q∤m means that the
reduced roots at a conductor q^j d with d|m and d>1 have
exact order d. All those mixed resultants are units. Their
angular residue is 1: reduction repeats the primitive d
roots with multiplicity φ(q^j), a multiple of q−1. The
unramified retained product has quadratic character (T/q).

For an odd square the discriminant prefactor at q is the
square N·q^(-(e+J)(N−1)), using the actual A-normalized
resultants. Therefore the exact local criterion is

    disc(F_N) is nonsquare in Q_q iff
      (T/q)=−1  OR  min(J, floor(max(V−e,0)/2)) is odd.

In particular for each fixed odd-square m and all but finitely
many q>m, V=0 for every J≥1 because the fixed H_m(1) is a
q-unit. The half of primes with positive character in #566
then give a **local square at the dominant q for every even J**.
This is not a rational counterexample; another prime may
witness nonsquareness. The result isolates exactly when the
pure packet could rescue a positive-character tower.

### Uniform obstruction: neither 3 nor 5 detects an odd-square degree

For every odd square N, the rational discriminant is a square
in both Q_3 and Q_5. This is a local statement, not a rational
counterexample.

To see the pure assertion, write N=m q^J as above. The classical
sets of indices with v_q(H_n(1))>0 are J_3={2,7,22} and
J_5={4,20,24}; none is an odd square. See
[Eswarathasan–Levine, p-Integral harmonic sums](https://www.sciencedirect.com/science/article/pii/0012365X90902349).
An independent reconstruction needs only the parent rule
n∈J_q => floor(n/q)∈J_q∪{0}, from
H_n=(1/q)H_floor(n/q)+S with S q-integral. The complete cleared
checks through 68 and 124, respectively, are closed under all
candidate children and prove exactly the quoted sets. Indeed a
least positive unlisted index would have a listed parent, hence
fall within the checked bounds.

If J≥2 is even, q^J F_N(1)−H_m(1) lies in q Z_q by grouping the
positive layers and the constant. Thus V≤e, so all pure
valuations are even and all pure angular units equal 1.
When J=0 there is no pure packet.

For q=3 the leading bands are X and X(1−X); the corresponding
geometric resultants are 1 and m≡1. Nonidentity tame roots are
always units. For q=5 the four leading polynomials are, in order,

    X;
    X(1+3X);
    X(X+1)(2X+1);
    4 X(X−1)(X²−X+1).

The nonzero roots other than 1 have orders 2, 4, or 6. They
cannot be nonidentity m-th roots because m is odd; every mixed
factor is a unit. Their contributions are G_m(r), since m−1
is even and the leading coefficients only contribute squares.
For order 2 or 4 they are 1 because m≡1 mod 8. For the
conjugate order-six pair r,r⁻¹, they are both 1 if 3∤m;
otherwise m≡3 mod 6. In that case their product is
4/((r−1)(r⁻¹−1))=4 (as r+r⁻¹=1), a square. The possible
root 1 contributes m, also square and nonzero modulo 5.
Thus T has positive character in all four bands. The square
discriminant prefactor gives the claimed local squares,
including when q ramifies.

## Finite checks and boundary

The independent SymPy replay computes exact whole-integer
resultants modulo no preselected precision, then strips powers
of q. It checks 43 actual and 258 constant-shifted rows,
including 4 actual depth-two rows, as well as 432 reciprocal
grouping congruences and 14 full local-square controls from exact
products at seven odd-square degrees. Constant shifts test the valuation
branches without claiming that a shifted example is the
standard harmonic polynomial. The separate C++17 census
checks 362,298 pairs of odd square 1<m<q for q≤50,000.
There are 20 cases with H_m(1)≡0 mod q but none modulo q².
It is a negative bounded search, not a proof that such an
odd-square seed never occurs.

    python3 Yamamura/Research/check_harmonic_pure_packet.py
    g++ -O3 -std=c++17 Yamamura/Research/find_harmonic_depth_two.cpp -o /tmp/harmonic-depth
    /tmp/harmonic-depth
    lake env lean Yamamura/Research/HarmonicPurePacket.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean 4.36.0: ordinary project verification passed 4,196 jobs, both
kernel replays, the import/axiom audit, and eight unit tests.
The existing pinned Mathlib cache was reused.

The Lean module checks the square-zero reciprocal expansion,
the cancellation of the linear shifts, the individual
parity, exact finite layer count, the finite reciprocal tree
checks and abstract pruning, and the two quinary factorizations. The local-field
formula and its discriminant application above are proved
in prose and checked by independent exact resultants, not
asserted as Lean endpoints. A singular nonidentity tame
root still requires a mixed norm computation. The arbitrary
strict-Q3 degree remains open.

## Lean verification status

`Yamamura.Research.HarmonicPurePacket` compiles under Lean 4.36 and is kernel-checked: reciprocal shift cancellation, parity and layer counting behind the exact pure valuation `e+2(J−j+1)−1+1/(q−1)`, the finite 3/5 harmonic trees and quinary factors. Registered as graph node `harmonic-pure-packet-input`. The local-field valuation proof and the discriminant squareclass conclusions in Q3 and Q5 remain unformalized.
