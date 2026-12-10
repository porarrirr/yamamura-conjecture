# Above-degree signed squareclasses by quadratic deflation

Refs #1 (scope comment 7567476386), #455/#462/#468/#469/#492.
This uses the actual derivative and separates the complementary
Frobenius sign from the stationary angular data. It does not
assert that a paired column is always rescued.

Let p>n be odd, A=L F_n (or a constant shift of it), and let
Abar be its monic reduction after dividing by the leading unit.
Its derivative is a nonzero scalar multiple of G_n, which is
separable mod p. Put S=gcd(Abar,G_n) and B=Abar/S^2. Then
S and B are both squarefree, coprime, and every singular
residue root has multiplicity two. For each monic irreducible
factor s of S let K_s/Q_p be the unramified field of degree
d_s=deg s, and xi_s the unique lift of a chosen residue root
to a nonidentity n-th root of unity in K_s. Assume A is
separable, as it is for the actual harmonic input. Write

    C_s = -2 A(xi_s)/A''(xi_s),
    e_s = v_p(C_s)=v_p(A(xi_s)),
    u_s = (p^-e_s C_s) mod p in F_(p^d_s)^*.

Let b_even be the number of even-degree irreducible factors of
B, counted without multiplicity. The exact two discriminant bits
are

    v_p(Disc(A)) = sum_s d_s e_s,
    Legendre(p^-v Disc(A),p) =
        (-1)^b_even * product_s Legendre(N_(F_(p^d_s)/F_p)(u_s),p).

The leading coefficient is a unit and its discriminant
power is even. For the actual harmonic input one can simplify
C_s to -(2/n) xi_s(xi_s-1) F_n(xi_s). In particular xi_s is
a square in the residue field when n is odd; the factor
xi_s-1 must still be retained. Neither the complementary sign
nor this curvature may be dropped.

## Proof

Over K_s expand A(xi+z)=A(xi)+b z^2 V(z), where
b=A''(xi)/2 is a unit and V belongs to 1+z O_K[z].
There is a unique square root of V in 1+z O_K[[z]]
by formal coefficient recursion since 2 is a unit.
The coordinate w=z sqrt(V(z)) has formal inverse
z=g(w)=w+O(w^2), with integral coefficients.
All evaluations converge in the open unit disk, and the
two roots there correspond to w=+/-sqrt(C_s). Then

    g(w)-g(-w) = 2w (1+c_1 C_s+c_2 C_s^2+...).

The trailing factor is a unit of K_s, so the quadratic
cluster discriminant has the same valuation and squareclass
as C_s. In particular this argument works at even or odd
depth and uses no individual lift of either root of A.

Hensel lifts the simple part B to a coprime monic factor
over Q_p. Its discriminant is a unit with the same residue
character as Disc(B). For a squarefree polynomial over F_p,
the square root of its discriminant is the Vandermonde in
its roots, and Frobenius changes the Vandermonde by the
sign of its permutation. An orbit of even degree contributes
a minus sign. This proves the B factor in the formula.

Differences between different clusters are units. Between
two quadratic clusters the raw product of four differences
is invariant under reversing their order, and hence the
product over unordered cluster pairs descends to Q_p.
Its square is the whole between-cluster factor. Differences
between the simple and the singular parts already give a
rational resultant squared. The remaining within-cluster
differences run over Frobenius conjugates of each representative,
so contribute Norm_(K_s/Q_p)(C_s) up to unit squares. These
give both displayed formulas.

This replaces the large complementary stationary resultant
with squarefree-factor parity on B. The parity can be found
by distinct-degree gcds, without equal-degree factorization.
It does not make the deeper lift of A(xi_s) unnecessary, and
a nonsplit degree must weight the valuation by d_s.

## Exact independent replay

`node Yamamura/Research/check_morse_squareclass_deflation.js`
checks the formula on 308 actual (n,p) rows: odd degrees
5,7,9,13,15,21,25,27,33,41,49, every odd prime n<p<=151.
There are seven singular rows and one nonlinear singular
case. A separate exact synthetic constant shift of 20*31
on L F_25 at p=31 preserves the derivative and has two split
depths 1 and 2, illustrating the mixed-depth case; it is not
an actual harmonic degree result.

The independent rational check is Bareiss on the exact
multiplication matrix in Q[X]/G_n, without root approximations.
The local replay computes the complementary sign both by its
finite-field discriminant and by distinct-degree parity.
It lifts xi by powers of the residue variable in the unramified
quotient, using the fact that powers of p raise precision in
Lean 4.36.0 compiles `Yamamura.Research.MorseSquareclassDeflation` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.MorseSquareclassDeflation` and `Yamamura.Target`; import/axiom audit clean).
First formal target: the within-cluster squareclass and the
finite-field Vandermonde parity; first research gap: prove a
useful sign restriction on the actual B/curvature data in a
degree-dependent collision sector, or find a different witness.

## Lean verification status

`Yamamura.Research.MorseSquareclassDeflation` compiles under Lean 4.36 and is kernel-checked: division-free quadratic completion `4a·q(x) = (2ax+b)² + (4ac−b²)`, exact second-order remainder, critical-value collapse to the discriminant term — the Morse local model input — and even-degree factor sign parity. Registered as graph node `morse-squareclass-deflation-input`. The full `S²B` discriminant factorization, distinct-degree parity, and uniform rescue of paired columns remain unformalized.
