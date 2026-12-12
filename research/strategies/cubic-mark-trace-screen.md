# Restrict cubic activation to its split-lift sector

Refs #1, #712, #715. Exploration; no fixed endpoint or graph change.

Let q be prime, n=q², L=lcm(1,…,n), A=L F_n, and assume
q≡1 mod 3. Write K=Q(ζ_q) and let E be its cyclic cubic subfield.
For the degree q² the element D_E of #715 is the product of the
two critical-value norms from conductors q and q² to E. No
coprimality of their norms is assumed.

## A trace support test for a nonsplit conductor

Let H be any subgroup of (Z/qZ)^×, and let p≠q be a rational
prime whose Frobenius at q generates H. If A has a root α
of exact order q in characteristic p, then every α^h
for h∈H is a root. Consequently every shifted moment

    T_j = Tr_{K/K^H}(ζ_q^j A(ζ_q))

is zero at the place of K^H below α. In particular p divides
the rational norm of T_j for every j. This gives an all-prime
support gcd using only [K^H:Q]-degree norm products. To
compute the traces, fold A into coefficients a_i mod X^q−1.
The constant term of T_j is |H| a_{−j}, and the coefficient
on the period for coset C is sum_{u∈C} a_{u−j}.
This is a necessary condition, not a converse.

At q=223, H of order 37 has index six. The exact gcd for j=0,1,2,3
is 16, so the lower critical packet is absent for every odd p
of order 37 modulo 223. At primes where the order grows by 223
in passing to 223², upper contact forces the short constant
row B described below to vanish at a primitive lower root.
Its first three trace norms have gcd 8, independently excluding
this order-37 sector in the upper layer whenever the top kernel acts.
If the order stays 37 at 223², this argument only excludes lower
contacts, not upper ones.

## The cubic-pencil gate (all Frobenius types)

Suppose p>q² splits in E and its order grows by q on lifting
from q to q². At a primitive upper root z put y=z^q.
The polynomial X^q−y over the lower residue field is irreducible:
each root has order q² and hence residue degree exactly q over
that field. The vanishing of A(z) forces its constant row in the
basis 1,z,…,z^(q−1) to vanish. Dividing by the p-unit
L/(q lcm(1,…,q)), that row is

    B(Y)=q lcm(1,…,q) + sum_{j=1}^q (lcm(1,…,q)/j) Y^j.

The lower root y has the same cubic branch label as the upper
root, by reduction of the Galois label from q² to q.
Thus the upper support in each branch is contained in the
corresponding support of C_B=N_{K/E}(B(ζ_q)). Write
C_A=N_{K/E}(A(ζ_q)). For any C∈E with conjugates c_i,
define N(C)=prod c_i and J(C)=sum_{i<j} c_i c_j.
At a split prime, two distinct branches of C vanish only if
p divides both N(C) and J(C). Cross packets can be active
only if p divides gcd(N(C_A),N(C_B)).
So when p avoids these three rational gcds there can be at
most one active cubic branch of the full D_E. If such a prime
is marked by #715, its nonzero character pairing forces the
only active branch to have odd valuation. The full cleared
critical resultant, hence the rational discriminant, has odd
valuation at this prime.

At q=223 the three gcds are all 1. The lower N,J have
15,915,875 and 10,610,592 bits, and the short row N,J have
71,202 and 47,470 bits. These are exact gcds of the full integers,
not residue screens. The lower cubic case and short row independently
have no prime supporting two distinct cubic labels. Globally, an
activation prime with nontrivial relative Frobenius is thus an odd
rational witness, even without assuming the discriminant is locally
square at any other place.

## Why the remaining class is a real obstruction

At q=223, #715 forces a marked prime above n whose order at q
is 1 or 37. If it is not already an odd rational witness,
the lift condition above confines it to ord_{q²}(p) dividing 37.
A lower-order-37 prime in this surviving class would have
to have both odd branches in conductor q². The split-lift
condition still allows a fully split prime as well.

The auxiliary quartic condition alone does not exclude either
type. The Kummer closure in #715 has group V_4⋊C_3≅A_4:
the dyadic support gives a rank-two squareclass group and
the cyclic cubic generator rotates its three nonzero classes.
Its maximal abelian subfield is E. Its intersection with
Q(ζ_{223²}) is therefore exactly E. For each of the 37 residues
in the subgroup of order 37 modulo 223², the compositum has
four compatible Frobenius elements, three giving the quartic
type (2,2). [Chebotarev](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf) gives density 3·37/(4·222·223)=1/1784
over rational primes for this combined class. These primes
need not actually have a harmonic contact. Concrete checks:
497291 is fully split at conductor 223²; 1345441 has order 37
there. The #715 quartic has two irreducible quadratic factors
at each, while the exact gcd of F_n and X^n−1 in the corresponding
finite field is 1 in both cases. They are compatibility controls,
not witnesses.

## Replay and scope

    python3 Yamamura/Research/check_cubic_mark_trace_screen.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The cubic relative norms are computed by cyclic product doubling:
for a subgroup generator g, P_{2k}=P_k σ_g^k(P_k). Products
are folded first modulo X^q−1, then modulo Φ_q. Extract the
three coordinates in the period basis and use exact cubic
multiplication for J and N. The small row norm is also
checked by a direct integer resultant. The Lean file checks
the shifted moment expansion, preservation of root vanishing by a
coefficient-fixing endomorphism, the norm-factor implication, the two-branch pencil gate,
and nonzero valuation parity for a marked row with one active branch.
Lean/Mathlib 4.36 ordinary verification passed (8 tests, 4196 build
jobs, both kernel replays; 4 direct and 2500 transitive research imports).
The number-field bridge, Chebotarev statement, and large integer
arithmetic are not claimed as Lean results.

The next mathematical obligation is to exclude paired odd
branches in the split-lift sector using the actual coefficients
(or find a different forced prime with odd rational valuation).
This is not the complete 223² activation argument, nor a universal
solution to the simultaneous local-square and Hasse-sign conditions.
