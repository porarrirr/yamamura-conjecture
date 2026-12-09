# Exact 2-adic unit of the truncated logarithm discriminant

Refs #1. Independent of the odd-prime method in #2. Primary role:
mathematical research. Status: the core mod-8 determinant expansion is
Lean-verified; the cyclic-matrix and CRT specialization remains a prose
proof candidate. The final target and active route are unchanged.

## Claim

Let n >= 9 be an integer with n = 1 (mod 4), q = 2^a the largest
power of 2 <= n, G_n = 1 + X + ... + X^(n-1), and A = q F_n.
Work over R = Z_(2), the localization of Z at the odd integers.
Then A belongs to R[X] and

    D = q^(n-1) disc(F_n) = n Res(G_n,A)

is a unit of R with residue modulo 8 given by

| range | D mod 8 |
|---|---|
| q <= n < 5q/4 | 3n |
| 5q/4 <= n < 3q/2 | 7n |
| 3q/2 <= n < 7q/4 | n |
| 7q/4 <= n < 2q | 5n |

The endpoints are integers since q >= 8. Since n-1 is even, the
normalization factor is a square. An odd rational square in R is 1
modulo 8 (both its reduced numerator and denominator must be odd).
Consequently disc(F_n) is not a rational square unless either

* 3q/2 <= n < 7q/4 and n = 1 (mod 8), or
* 7q/4 <= n < 2q and n = 5 (mod 8).

Using the published alternating-group containment (see literature.md),
the conjecture follows for all degrees excluded by this criterion.
For square degrees, only the first of the two residual cases is possible.
In a complete dyadic shell [q,2q), q >= 32, precisely 3/4 of degrees
n = 1 (mod 4) are excluded. No assertion of natural density along
arbitrary cutoff positions is intended.

## Proof candidate

The derivative F_n' is G_n and the leading coefficient of F_n is 1/n.
The standard discriminant-resultant identity gives the displayed formula
for D: the sign (-1)^(n(n-1)/2) is +1 and swapping the arguments of
the resultant introduces no sign since n(n-1) is even. Scaling the
second argument by q contributes q^(n-1).

Let S = R[X]/(X^n-1) and T be the matrix of multiplication by X
on its monomial basis (the cyclic permutation matrix of size n).
Because G_n(1)=n is a unit, (X-1) and G_n are comaximal in R[X].
The Chinese remainder theorem decomposes S into R times R[X]/(G_n).
In particular the determinant of multiplication by A on S is
A(1) times Res(G_n,A), since G_n is monic.

Normalize by the unique term with maximal denominator valuation:
h = X^(-q) A in S, where X is invertible. Multiplication by X has
determinant (-1)^(n-1)=1, so the determinant of h equals that of A.
Also h(1)=A(1).

For k from 1 to n, the coefficient of X^(k-q) in h is q/k, and
the original constant coefficient contributes q X^(-q).
Since q >= 8, terms with v_2(k) <= a-3, including the original
constant term, vanish modulo 8. The only k with v_2(k)=a is q.
The terms of valuation a-1 are k=q/2 and, if n>=3q/2, 3q/2.
The terms of valuation a-2 are k=j q/4, for odd j in {1,3,5,7}
with k<=n. Thus in S modulo 8,

    h = 1 + 2B + 4C,
    B = X^(-q/2) + delta X^(q/2)/3,
    C = sum X^((j-4)q/4) over those odd j,

where delta=1 if n>=3q/2 and 0 otherwise. The coefficients 1/j
can be replaced by 1 in C modulo 2.

Write B and C also for their multiplication matrices on S.
For any integer r not divisible by n, tr(T^r)=0, since this
cyclic shift has no fixed basis vector. Every exponent in B
and C is nonzero and has absolute value < n. Also q<n since
q is even and n is odd. Hence tr(B)=tr(C)=0, and expansion of B^2
gives tr(B^2)=2 delta n/3; the shifts by plus or minus q have
zero trace.

For matrices over R, expand the determinant by principal minors:

    det(I+2B+4C) = 1+2 tr(B)+4 tr(C)+4 e2(B) (mod 8),
    e2(B) = ((tr B)^2-tr(B^2))/2 = -delta n/3.

The division by 2 in the identity for e2 occurs over R before
reduction, or equivalently e2 is the sum of all principal
two-by-two minors. This is not division by 2 modulo 8.
The Lean 4.36 module `Yamamura.Research.Mod8DeterminantExpansion`
kernel-checks this principal-minor formulation:
`det_one_add_two_smul_add_four_smul_zmod8` gives
`det(I+2B+4C) = 1+2 tr(B)+4 tr(C)+4 e2(B)` in `ZMod 8`,
and `det_one_add_two_smul_add_four_smul_zmod8_of_trace_eq_zero`
is the traceless form used here. Therefore det(h) is 1 if delta=0
and 5 if delta=1 modulo 8 (since n is odd), once the cyclic-shift
trace calculation is connected.

The number of terms in C is respectively 2,3,3,4 in the four
intervals. Evaluating h at 1 gives residues respectively
3,7,5,1, using 1/3 = 3 modulo 8. In particular h(1) is a unit.
By the CRT determinant factorization,

    Res(G_n,A) = det(h)/h(1) = 3,7,1,5 (mod 8),

respectively. This proves the claimed formula.

## Independent checks and limitations

CPython 3.13.5, SymPy 1.14.0. Ran a local equivalent of
the following script's two checks (the final script combines them):

    python3 Yamamura/Research/two_adic_discriminant_bands.py --sympy

63 degrees n=9,13,...,257: determinant of multiplication by A in
(Z/8Z)[X]/(G_n) via direct coefficient construction and Gaussian
elimination using odd pivots, without the CRT or trace formula.
All 63 matched; residue counts 3:18, 1:16, 5:15, 7:14.
11 degrees n=9,13,...,49: independently computed exact rational
discriminants using SymPy and normalized, all matched.
Square-degree negative controls n=25 and n=49 give residue 1;
the local criterion cannot prove their nonsquareness. It is not
a complete refutation or proof of the target.

The original author reported Lean/lake absent from PATH and DNS failure.
The determinant-expansion module has now been compiled locally with the
prescribed Lean 4.36.0 toolchain; the full standard repository checks are
recorded in the PR. Only the determinant-expansion declarations in
`Yamamura.Research.Mod8DeterminantExpansion` are claimed as formal.

## Next obligation

Specialize the now-formalized mod-8 determinant expansion to the cyclic
multiplication matrix and the CRT quotient. Concretely, define the
finite cyclic multiplication model, prove the trace and `B^2` principal
minor calculations, connect the CRT determinant factorization, and then
combine them with `det_one_add_two_smul_add_four_smul_zmod8`. Run the
standard tests and scripts/verify.py before any further formal status
changes.

The remaining arithmetic obstruction is now precisely the two
residual bands with their indicated congruences. A uniform
odd-prime argument for those degrees remains open; residue 1
modulo 8 proves neither rational squareness nor a counterexample.
