# The constant-free seed norm gives half-density prime towers from all seeds outside Q3

Refs #1 (scope comment 7583380411), #536, #539, #541, #549 and #565.
No changes to the fixed target, result, proof graph, route, workflow,
toolchain, or verifier. This extends #565's single-prime seed and
single-exponent conclusion, using a dyadic formula for the constant-free
block rather than a new pointwise selector for arbitrary Q3 degrees.

## 1. The constant-free block

Let m=s² with s>1 odd, let D_m=lcm(1,...,m), and write
H_m(X)=∑_{j=1}^m X^j/j and G_m(X)=(X^m−1)/(X−1). Define the positive
integer T_m=Res(G_m,D_m H_m). Positivity follows by pairing conjugate
nontrivial m-th roots; nonvanishing follows from the odd dyadic
fingerprint below. The resultant equals the product of the
corresponding integral cyclotomic norms, by G_m=∏_{d|m,d>1} Φ_d.

Let a=2^k≤m<2a. Here k≥3. The exact residues are:

| Range of m/a | [1,5/4) | [5/4,3/2) | [3/2,7/4) | [7/4,2) |
|---|---:|---:|---:|---:|
| T_m mod 8 | 3 | 7 | 1 | 5 |

**Proof.** In the ring Z_(2), replace D_m by a: the removed odd
unit D_m/a contributes an even power and hence 1 modulo 8.
For every root z≠1 of X^m−1, divide aH_m(z) by z^a. The product of
these monomials is 1. Only j with v₂(j)≥k−2 contribute modulo 8, so
the resulting factor is

    1 + 2 C_z + 4 B_z,
    C_z = z^(−a/2) + 3 1_{m≥3a/2} z^(a/2),
    B_z = ∑ z^(j−a), j∈{a/4,3a/4,5a/4,7a/4}, j≤m.

The coefficient 3 arises from 1/3≡3 mod 4. For B_z all odd
denominators give coefficient 1 mod 2. This congruence is in the
2-local cyclotomic integer ring. Its rational integers reduce
faithfully modulo 8: an integer divisible by 8 there has 2-adic
valuation at least 3, by integrality over Z_(2).

The sum of z^u over these roots is −1 whenever 0<|u|<m. In particular
∑ B_z is −l, where l is 2,3,3,4 in the four quartiles. Let S=∑ C_z and
E=∑_{z<w} C_z C_w in any ordering. The truncated product is
1+2S+4(−l+E) modulo 8. In Q1/Q2, S=−1 and ∑ C_z²=−1,
so E=((−1)²+1)/2=1. In Q3/Q4, S=−4 and ∑ C_z²=6m−16,
so E=16−3m is odd. Substitution proves the table. The same proof works
for any odd m≥9, including nonsquare seeds, though the conclusion
about powered discriminants below uses the square hypothesis.

## 2. Every qualifying prime lifts to every even exponent

Let q>m be prime and t≥1. Put N=m q^(2t). If the Legendre symbol
(T_m/q)=−1, the rational discriminant of F_N is nonsquare for **every**
such t. No assumption that s is prime is used.

Indeed q^(2t)≤N<q^(2t+1); reduction of the q-integral polynomial
q^(2t) F_N is H_m(X)^(q^(2t)) over F_q, since only indices j q^(2t)
survive and the constant term vanishes. Among conductors d|N, d>1,
those not divisible by q are precisely the nontrivial divisors of m.
Let V be the positive integer product of their D_N F_N resultants.
The normalized leading block is the resultant of G_m with the displayed
Frobenius power. The factor D_N/q^(2t) is a q-unit raised to m−1;
D_m contributes another square unit. Thus (V/q)=(T_m/q):
the power q^(2t) is odd. This argument takes place in a splitting
field of G_m over F_q, whose roots are separable since q>m.

The negative symbol gives a rational prime r≠q with (r/q)=−1 and odd
valuation in V. At every other conductor d, q divides the prime-to-r
part of d. Its residue degree at r is the order of r modulo that
prime-to-r part, a multiple of ord_q(r), which is even. Consequently
every complementary norm has even r-valuation, including if r ramifies
in a conductor. The odd valuation survives in the full product,
and the discriminant differs by a rational square factor (N is an
odd square, the sign is positive, and D_N^(1−N) is a square).

The proof chooses no explicit r, and in general r need not exceed N.
It does not claim that the square discriminant question for the seed
itself is equivalent to nonsquareness of this block.

## 3. Density and finite Q3 controls

For every odd square seed m≥9 outside Q3, the mod-8 table implies
T_m is nonsquare. Hence the positive squarefree part has a nonprincipal
quadratic character: by quadratic reciprocity and the prime number
theorem for fixed residue classes, exactly half the primes in
asymptotic density satisfy (T_m/q)=−1. The same half-density conclusion
applies to **any** seed for which an independent certificate proves
T_m nonsquare, including the nine Q3 seeds below.

A concrete qualifying progression does not require factoring T_m.
Impose q≡1 mod 4 and q≡2 mod T_m in Q1/Q4; impose q≡1 mod 4 and
q≡−1 mod T_m in Q2. These specify coprime residue classes modulo
4T_m. By reciprocity, (T_m/q)=(q/T_m). The supplemental Jacobi
symbols (2/T_m) and (−1/T_m) are negative in the stated cases,
using the residue table. The half-density claim counts all
negative classes, not just this explicit one.

For each fixed t, the q-interval for degree N to be in Q3 of a given
dyadic scale has fixed endpoint ratio (7/6)^(1/(2t))>1. PNT in fixed
progressions therefore gives qualifying primes in every sufficiently
large such interval. Alternatively fix any one qualifying q. The
fractional parts of log₂ m + 2t log₂ q are equidistributed since
2 log₂ q is irrational (unique factorization), so the resulting tower
has Q3 exponent density log₂(7/6). No uniform effective threshold
over all seeds or all t is asserted.

The C++17 replay independently computes 124 odd-degree mod-8
determinants (9≤m≤255) via the full cyclic algebra divided by the
unit eigenvalue at 1. A field resultant search gives a negative
symbol for each of the 40 odd roots 3≤s≤81, using nine independent
cyclic-matrix cross-checks. Its Q3 seeds and first qualifying q are

    s:  5   7   21   29   41    57    59    79    81
    q: 31  53  449  857  1733  3257  3491  6247  6637

For example, at s=5 the normalized constant-free norm reduces
to 11 modulo 31, a nonsquare. An independent exact integer SymPy
resultant gives T_25≡26 mod 31, differing from 11 by the predicted
even power of the denominator unit. The other exact resultant controls
were m=9,49,81,121. Their respective (q,T_m mod 8,T_m mod q)
were (11,3,10), (53,1,20), (97,7,56), (131,5,128). This gives every degree 25·31^(2t),
t≥1, without constructing any such polynomial. Each successful
finite modular witness establishes the half-density family for that
seed; it is not merely a finite degree check.

## Reproduction and boundary

    g++ -O3 -std=c++17 Yamamura/Research/check_constant_free_seed_towers.cpp -o /tmp/seed-towers
    /tmp/seed-towers
    lake env lean Yamamura/Research/ConstantFreeSeedTowers.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean 4.36.0: targeted compilation and the ordinary project verifier
(4,196 jobs, both kernel replays and import/axiom audit) passed; eight
unit tests passed. The C++ replay took 7.634 seconds. Mathlib was
the existing pinned cache; a fresh cache download was not needed.

The Lean module verifies the arbitrary-commutative-ring product
truncation and moment relation, the final mod-8 residues, and their
nonsquare obstruction. The cyclotomic and Legendre transfer and the
density steps are the mathematical argument above, not linked Lean
endpoints. The next pointwise obstruction is to cover the primes with
positive character for a fixed seed and degrees without a qualifying
dominant prime power. These facts do not settle arbitrary Q3 odd squares.

## Lean verification status

`Yamamura.Research.ConstantFreeSeedTowers` compiles under Lean 4.36 and is kernel-checked: truncation of the harmonic product, the moment identity, and the dyadic quartile residue arithmetic `(3,7,1,5) mod 8` behind the half-density prime towers. Registered as graph node `constant-free-seed-towers-input`. Cyclotomic transfer, the density statements, and explicit valuation primes remain unformalized.
