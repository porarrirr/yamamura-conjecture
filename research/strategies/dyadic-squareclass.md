# Dyadic square-class formula and an obstruction to fixed local prime sets

Refs #1 and draft #2 (9620edb44d05d1750d8f2257e9f8c5342f6ffd96).
Primary role: mathematical research. The mod-8 principal-minor determinant
expansion, cyclic-shift trace/diagonal/sign facts, sparse cyclic zero-diagonal
expansion, and finite ZMod 8 residue exclusions are now Lean-checked. The
exact cyclic pair count, CRT/resultant connection, coefficient reduction,
and local-field obstruction remain proof candidates. No change to target
or active route (exploration).

## Dyadic theorem

Let n >= 9 be odd, q = 2^e <= n < 2q (e >= 3),
G_n = 1 + X + ... + X^(n-1), and R = Res(G_n,q F_n).
Then R is a 2-adic unit and, in increasing quarter-intervals of [q,2q),
its residues modulo 8 are respectively 3,7,1,5.

Proof: work in the free rank n algebra B = Z_(2)[X]/(X^n-1).
Let T denote multiplication by X; T is a cyclic permutation matrix.
As n is odd, det(T)=1. Since e>=3, retaining just the coefficients
with 2-adic valuations 0,1,2 in q F_n gives
```
q F_n(T) = T^q (I + 2 U + 4 V) mod 8,
U = T^(-q/2) + [n >= 3q/2] * 3 T^(q/2) mod 4,
V = sum_{j odd, 1 <= j <= 4n/q} T^(jq/4-q) mod 2.
```
The constant term q is zero mod 8. Indeed, for k=2^s j with j
odd, q/k=2^(e-s)/j, so exactly s>=e-2 survive.
All powers appearing in U,V have nonzero exponent mod n; their traces
in the rank n algebra vanish. Write e2(U) for the sum of principal
2x2 minors. Expanding the determinant by column multilinearity yields
det(I+2U+4V)=1+2 tr(U)+4 tr(V)+4 e2(U) mod 8.
The kernel-checked Lean 4.36 form of this expansion is
`Yamamura.det_one_add_two_smul_add_four_smul_zmod8_of_trace_eq_zero` in
`Yamamura.Research.Mod8DeterminantExpansion`, where `e2` is represented
directly as a sum of principal two-by-two minors rather than by division
in `ZMod 8`. `Yamamura.Research.CyclicShift` verifies the cyclic-shift
trace, diagonal, and odd-length determinant-sign facts used here.

For any nonzero shift a used in U, tr(T^a)=tr(T^(2a))=0, since
0<|2a|=q<n. Hence e2(T^a)=0 by the integral identity
2 e2(W)=tr(W)^2-tr(W^2). If both shifts occur, the cross term is
3(tr(T^(-q/2))tr(T^(q/2))-tr(I))=-3n, odd. Therefore the full rank n
determinant is 1 if n<3q/2 and 5 otherwise, modulo 8.

Over Z_(2), the factors X-1 and G_n are comaximal because G_n(1)=n
is a unit. Chinese remainder gives B = Z_(2) x Z_(2)[X]/(G_n).
Consequently det(q F_n(T))=(q F_n(1))*R, where the second factor is
the determinant of multiplication by q F_n on the monic quotient,
i.e. its resultant. The first factor is a unit and has residue
1+2(1+3*[n>=3q/2])+4c mod 8, where c is the number of positive odd
j<=4n/q, namely 2,3,3,4 in the four quarter-intervals. Its residues
are 3,7,5,1. Dividing the full determinant by these residues gives
3,7,1,5 (each odd residue is self-inverse mod 8). QED.

The published identity disc(F_n)=(-1)^(n(n-1)/2) n q^(-(n-1)) R
now implies, for n=1 mod 4, that disc(F_n) is a square in Q_2 iff
n R=1 mod 8. In particular, the first two quarters always give a
nonsquare; the third gives a nonsquare iff n=5 mod 8, and the fourth
iff n=1 mod 8. For e>=5 exactly 3/4 of degrees n=1 mod 4 in each
dyadic block are resolved by this test. For odd square degrees the
only unresolved quarter is the third. This includes infinitely many
square degrees not covered by the prime-power odd-exponent theorem
in the 2025 article. The previously published containment A_n <= Gal
is still an external prerequisite, not formalized here.

## Stronger obstruction: any fixed set of local fields misses infinitely many squares

Let S be an arbitrary finite set of primes. Enlarge S to include 2 and
define the positive integer
M = lcm(8, {p : p in S odd}, {p^j-1 : p in S odd, 1<=j<=p-1}).
Then infinitely many square integers n have disc(F_n) in Q_p^{*2}
for every p in S. This is a statement about actual local square classes,
not just failure of the residue checker in draft #2.

For each sufficiently large e, choose t=1 mod M in
[sqrt(3*2^e/2), sqrt(7*2^e/4)). Its length is a positive constant
times 2^(e/2), so eventually exceeds M. Set n=t^2. Thus n=1 mod M,
n is an odd square, and n lies in the third dyadic quarter.
The dyadic theorem makes disc(F_n) a square in Q_2.

Fix an odd p in S and take n>=p. Write q_p=p^a<=n<p q_p,
m=floor(n/q_p) in [1,p-1], H=sum_{i=1}^m X^i/i in F_p[X].
Reduction of q_p F_n is H^(q_p). Each root alpha of H belongs to
some finite field of degree j<=deg H<=p-1 over F_p. At alpha=0,
G_n(alpha)=1; at alpha=1, G_n(alpha)=n=1 in F_p. For any other root,
alpha^(p^j-1)=1 and n=1 mod (p^j-1); hence
G_n(alpha)=(alpha^n-1)/(alpha-1)=1.
The resultant product over all roots, with multiplicity, yields
Res(G_n,H)=lc(H)^(n-1)*product G_n(alpha)=lc(H)^(n-1);
the interchange sign is +1 since n-1 is even. Therefore
Res(G_n,q_p F_n) mod p = Res(G_n,H)^(q_p)
is a nonzero square. Because p does not divide n (n=1 mod p),
the discriminant identity shows an even p-adic valuation and a
square nonzero unit residue. Hensel's lemma implies the discriminant
is a square in Q_p. This holds for every p in S. QED.

This refutes the auxiliary conjecture that some uniform bound B suffices
to find a nonsquare local witness at p<=B for every n=1 mod 4. It
does NOT refute Yamamura's conjecture, and does not exclude witnesses
at primes growing with n, nor other global arguments.

## Independent calculation

Python 3.13.5, direct determinant in (Z/8)[X]/(G_n), no use of the
trace derivation in computing the matrix. All 125 odd degrees
9<=n<=257 match; residue counts (1,3,5,7)=(31,32,31,31).
2.26 seconds elapsed, 96144 KB peak RSS for command:
```sh
python3 Yamamura/Research/dyadic_squareclass_check.py 257
```
The script also constructs explicit square degrees for four finite
prime sets; these are checks of the construction's integer inequalities
and congruences, not huge independent resultant computations.
For S={2,3,5}, M=96720, t=483601, n=233869927201, e=37.
For S={2,3,5,7}, M=46480495370400, t=46480495370401,
n=2160436449877868794186900801, e=90.

## Formalization obligations and handoff

The original runtime lacked Lean 4.36/lake and git access. The small Lean
module `DyadicSquareclass.lean` now kernel-checks the residue implications
in module form; `Mod8DeterminantExpansion.lean` and `CyclicShift.lean`
formalize the abstract determinant expansion and cyclic permutation facts.
Repository test and verifier results are recorded in the PR. The first
remaining substantive goal is the exact cyclic opposite-pair count and
coefficient reduction, then connection to the monic quotient resultant
using CRT. After that formalize the reduction and Hensel criterion above,
with the fixed Target.lean unchanged.
Next commands after checkout:
```sh
lake exe cache get
lake env lean Yamamura/Research/DyadicSquareclass.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
Main mathematical obstacle remaining: a witness whose prime is allowed
to grow with n, or a global non-square argument that handles the third
quarter of odd square degrees. Do not attempt to prove uniform fixed
prime coverage, which the construction rules out.

Literature: Cullinan–Gajek-Leonard, INTEGERS 25 (2025), #A39,
https://math.colgate.edu/~integers/z39/z39.pdf, Eq. (2) and Theorem 3.
