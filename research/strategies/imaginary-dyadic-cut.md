# Imaginary quadratic dyadic content at prime-power and mixed Q3 degrees

Refs #1, #465, #474, #539, #566, #655, #657, #658. This uses actual
harmonic coefficients, not a putative distribution of nonsplit
prime divisors. It adds the imaginary, 2-split, quadratic case
to the previous real quadratic content approach of #474.

Let n=s² be odd in strict dyadic Q3, K=floor(log₂ n), and
A=L_n F_n with L_n=lcm(1,...,n). Let q≡7 mod 8 be a prime
dividing s, E=Q(sqrt(-q)), and n=q^(2a) n₀. Fix compatible
roots of unity, so the quadratic subfield of Q(ζ_d) for
q|d is identified using ζ_d^(d/q)=ζ_q. Define

    T = Π_{d|n, q|d} N_{Q(ζ_d)/E}( A(ζ_d) ) ∈ O_E.
    J₀ = Π_{1<d|n₀} N_{Q(ζ_d)/Q}( A(ζ_d) ).

Then the actual full cyclotomic product is J₀ N_E(T). In
particular it equals N_E(T) at pure prime powers. At odd
square n this is the rational discriminant squareclass (#539).
Write g for the positive coefficient gcd of T on the integral
basis 1,(1+sqrt(-q))/2.

## The actual dyadic words

At **each** dyadic embedding of E, the following scalars are
the exact residues of T modulo 8:

| Family | Residue of T |
| --- | --- |
| n=q^(2a), q≡23 mod24 | 3 |
| n=q^(2a), q≡7 mod24 | 7 |
| n=q^(2a) 3^(2b), a,b>0, q≡7 mod24 | 5 |
| All other mixed n in these hypotheses | 1 |

To derive this, use B=2^K F_n and set X=ζ_d^(2^(K−2)). All
terms except the six leading dyadic slots vanish modulo 8,
and the remaining exact expansion is

    B(ζ_d) = X^4 [1+2 C+4 D]  (mod 8),
    C=X²+X⁻²,    D=X²+X⁻³+X⁻¹+X.

The relative norm of X^4 is 1. Indeed on the q-primary part
the subgroup of quadratic residues has a multiplier u such
that u−1 is invertible (already modulo q); thus the sum of
its exponents is zero. On the remaining odd part the full
unit group pairs exponents by negation. For a finite list of
conjugates, the norm is consequently 1+2 Tr(C)+4 e₂(C)+4 Tr(D)
modulo 8, and before reducing mod 2 the symmetric coefficient
satisfies 2e₂(C)=(Tr C)²−Tr(C²).

For d=q let P(k)=Σ_{u square mod q} ζ_q^(ku); using the other
embedding swaps P(k) and P(−k). Nonzero k satisfies
P(k)+P(−k)=−1. Since 2 is square mod q, P(2)=P(1).
Therefore Tr(C)=−1, Tr(C²)=2r−1 with r=(q−1)/2 odd,
and e₂(C)=1−r even. Put ε=1 if −3 is a square mod q and
ε=0 otherwise. The parity of Tr(D)=P(2)+P(−3)−1 is ε.
So the words of the individual pure conductors are
7+4ε modulo 8 for d=q, and 5 for every d=q^j, j≥2:
in the latter case all traces of ζ_d^k for 1≤|k|≤4
vanish by summing the q-power fibres, while the relative
degree is odd. Replacing ζ_d by X applies a Galois
automorphism preserving these scalar conclusions.
The product over the 2a pure conductors is M=3+4ε.
Here ε=1 iff q≡1 mod3, since −3 is the discriminant
of the primitive-cube-root polynomial.

For completeness, take d=q^j m with m>1, gcd(m,q)=1,
and temporarily replace X by ζ_d. Restoring X applies the
same automorphism on E throughout, so it does not affect
the final scalar word. For j≥2 all nonconstant traces
in the expansion vanish and the relative degree
r q^(j−1) φ(m) is even, giving word 1. For j=1 the exact
trace rule is

    Tr(ζ_{qm}^k) = P(k m⁻¹) c_m(k),

where m⁻¹ in the period is taken modulo q, and c_m is the
Ramanujan sum. This multiplier is essential: the elementary
CRT expression for ζ_{qm} in terms of ζ_q and ζ_m determines
it. For k=±1,±2,±4, c_m(k)=μ(m). Thus
Tr C=−μ(m), Tr C²=2rφ(m)−μ(m), so the part of the word
excluding 4 Tr D is 1 for μ=0 and 3 for μ=±1.

If 3∤m, a nonsquarefree m gives 1; a squarefree m>1
gives M, since c_m(3)=μ(m). If m=3^e u with (u,3q)=1,
only squarefree u and e=1,2 can contribute. At e=1 the
word is 3+4(P((3u)⁻¹)+1); at e=2 it is
1+4P(−3(9u)⁻¹), with each period read modulo 2. The
two period arguments have quotient −1 modulo q, so
their period sum is −1 and the **paired word is 3**,
even if each word separately is not a scalar. This is
where ignoring the CRT multiplier loses the mixed
3-power family. If there are k other distinct primes
besides q and 3, the squarefree u count is 2^k, and the
3-free nonidentity squarefree count is 2^k−1.
The mixed contribution is therefore M if 3∤n₀ or k≥1,
and 3 if n₀ is a pure positive 3-power. Multiplying by
the pure contribution M proves the table.

Finally A differs from B by the odd integer L_n/2^K,
raised in the product to (n−n₀)/2, which is even since
n,n₀ are odd squares. It contributes 1 modulo 8.
All assertions about the table therefore apply to the
actual integral T without changing its content.

## Content, and exact locations forced under a square hypothesis

For any odd-at-2, nonzero T∈O_E, its rational norm is a
square iff T/g is an integral square up to sign. Indeed
the primitive ideal (T/g) has no inert prime divisor and
at most one place above each split prime; the norm
parity then makes all remaining exponents even,
including the ramified exponent. The class group
has no 2-torsion. One elementary proof: a 2-torsion
ideal class is represented by I with conjugate I=uI
and u conjugate(u)=1. Write u=v/conjugate(v) using
v=1+u unless u=−1, when v=sqrt(-q). Thus vI is an
invariant ideal, a product of rational ideals and the
unique ramified prime, which is principal generated by
sqrt(-q). So the ideal square root is principal.
Units of E are ±1, and the converse follows by taking
the positive rational norm.

If the table word is 3 or 5, norm squareness therefore
forces g≡3 or 5 mod8: at a dyadic place the sign and
unit square give ±1. Consequently at least one prime
p≡3,5 mod8 has **odd** v_p(g). Such a p has either two
odd place depths if split (both minima of the same
parity because the rational norm valuation is even),
or one odd inert depth. It is not the prime q.
For n=q^(2a), q≡23 mod24 this is necessary for the full
discriminant to be square. For n=q^(2a)3^(2b),
q≡7 mod24 it concerns the **q-containing subproduct**,
and is necessary for the full square only if J₀ is
itself square. Independently, an odd inert prime in
J₀ immediately certifies the full nonsquare, since
the E-norm has even valuation there (#566 gives such
inert primes for suitable inflations). Do not omit J₀.

At the actual degrees n=167² and 239², independent
leading-digit gcds exclude every nonidentity singular
factor at p≤n with p≡3,5 mod8 (1,526 and 2,906 primes,
respectively). Thus a hypothetical square at either
degree would require an actual *above-degree* marked
prime with paired projected odd depth (or an odd inert
depth), not just a residue in an abstract model. No
absence of such larger support or new degree frontier
is asserted. The excluded x=1 factor matters at
p=13 in the first example and p=3,11 in the second.

## Replay and gap

    python3 Yamamura/Research/check_imaginary_dyadic_cut.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The exact independent replay multiplies conjugates in a
cyclic FLINT quotient, including the 3/9 orientation
check in the actual n=441, and tests the marked local
primes in the two actual prime-square degrees. Lean
checks the truncated product and Newton identities,
residue-word algebra and content implication. The
cyclotomic trace, ideal-class and leading-digit linkages
are separate written mathematics. The next obligation
is to rule out the actual marked paired/inert primes
uniformly, or find a private odd or nonsquare-unit
witness; this does not claim a universal prime selector.
