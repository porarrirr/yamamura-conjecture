# Degree-dependent square sieve: density one and sparse squarefree kernels

Refs #1 and #2 (exploration, target node; no selected route). Primary role:
mathematical research. The monomial special case of #2 is the local input,
but the degree-dependent prime bands and analytic conclusions are separate.
This does not prove the full conjecture. The finite arithmetic input that the only positive multiple of q below 2q up to n is q itself is now Lean verified; the local resultant and sieve arguments are not.

## 1. Local equivalence, including ramified primes

Let n>1, n=1 mod 4, p an odd prime, and q=p^e, e>=1, with q<=n<2q.
Write G_n=1+X+...+X^(n-1), A=q F_n. All coefficients of A belong to
Z_(p), and A mod p = X^q: the only positive multiple of q at most n is
q, and every other coefficient has positive p-adic valuation.
The arithmetic singleton statement is kernel-checked in
`Yamamura.Research.PowerBandMultiples` as `filter_dvd_Icc_eq_singleton`;
the coefficient reduction itself remains unformalized.

Let R=Res(G_n,A). Since G_n is monic, reduction of the resultant commutes
with reduction of coefficients. Therefore R mod p =
Res(G_n,X^q)=((-1)^(n-1))^q=1. This identity remains valid when p|n,
because it is an identity of resultants with multiplicities, or follows
by taking the determinant of multiplication by X^q in the quotient.
In particular R is a p-adic unit, and is a square in Q_p by Hensel's
lemma for Y^2-R at Y=1 (p odd).

Using F_n'=G_n and lc(F_n)=1/n, the discriminant is
D_n = n q^(-(n-1)) R, since n=1 mod 4. As n-1 is even,

    D_n in Q_p^{*2}  iff  n in Q_p^{*2}.                 (1)

Equivalently v_p(n) is even and its p-free unit is a nonzero quadratic
residue modulo p. In particular if D_n is a rational square, n is a
quadratic residue or zero modulo every such p. This necessary condition
also holds if p divides n; it does not incorrectly treat zero as a
nonresidue. For square n, (1) never detects nonsquareness.

This is the m=1 specialization of the general local formula in draft #2.
For the discriminant identity and known alternating containment see
Cullinan--Gajek-Leonard, INTEGERS 25 (2025), A39, equations (1)--(2):
https://math.colgate.edu/~integers/z39/z39.pdf

## 2. Unconditional quantitative density theorem

Claim: the number of possible exceptional positive degrees <=Y is
O(sqrt(Y) log(2Y)); in particular the symmetric group has natural
density one (using the published alternating containment and the
published result for n not congruent to 1 mod 4).

Fix a large real X, I=[X,3X/2] intersect Z, and let E consist of n in I
with n=1 mod 4 and D_n a rational square. Write M=|E|. Choose primes
P={p odd: sqrt(3X/4)<p<=sqrt(X)}. For each n in I and p in P,
p^2<=n<2p^2, so (1) implies E mod p lies among the (p+1)/2 square
residues including zero. The prime number theorem on this fixed-ratio
interval gives |P| asymptotic to (1-sqrt(3)/2)*sqrt(X)/log(sqrt(X)),
hence |P| >> sqrt(X)/log X.

Set S(t)=sum_{n in E} exp(2 pi i n t), and let c_p(r) count E in a
residue r. Finite Fourier orthogonality and Cauchy--Schwarz give

    sum_{a=1}^{p-1} |S(a/p)|^2
      = p sum_r c_p(r)^2 - M^2
      >= (2p/(p+1)-1) M^2 >= M^2/2.

The reduced fractions a/p here are distinct and separated modulo one
by at least 1/X, since p<=sqrt X. The additive large sieve, in its
separated-frequency form with interval length H and spacing delta,

    sum_j |sum_{n in interval} b_n exp(2 pi i n t_j)|^2
      <= (H-1+delta^(-1)) sum_n |b_n|^2,

gives sum_{p in P} sum_{a=1}^{p-1}|S(a/p)|^2 <= O(X) M
(take b_n=1_E(n), H<=X/2+2). Combining, if M>0,

    M <= O(X/|P|) = O(sqrt(X) log X).

Cover [1,Y] by decreasing geometric intervals of ratio 3/2; the
geometric sum of sqrt(X) log(2X) is O(sqrt(Y) log(2Y)). Finite small
degrees do not affect the bound. This is unconditional as ordinary
mathematics, not a Lean-checked claim. Additive large sieve source:
H. L. Montgomery and R. C. Vaughan, "The large sieve", Mathematika
20 (1973), 119--134, Theorem 1:
https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf
PNT in fixed-ratio intervals is the ordinary prime number theorem.

This addresses the density-one question explicitly posed for the
logarithmic family in section 7 ("The logarithmic discriminant") of
the October 2026 preprint Galois groups of Taylor polynomials:
prescriptions and arithmetic families:
https://hexagonmath.org/2610.00527v3
It is not a proof that the exceptional set is empty.

## 3. Stronger sparsity of squarefree kernels

Claim: for every epsilon>0, the number of distinct squarefree kernels
d of possible exceptional degrees n in [X,3X/2] is O_epsilon(X^epsilon).
In particular the number of exceptional squarefree degrees <=Y is
O_epsilon(Y^epsilon).

Use primes P'={p: 3X/4<p<=X}. For n=d t^2 in I, d positive odd
squarefree and p>3X/4>sqrt(3X/2) for large X, so p does not divide t.
Equation (1) applies with q=p. Thus (d/p)=(n/p)=1 for each p in P'
except possibly p|d, for which it is zero. There is at most one such
prime divisor of d, since d<=3X/2 and the product of two such primes
exceeds 3X/2. Consequently for every eligible d,

    sum_{p in P'} (p/d) >= |P'|-1,

by quadratic reciprocity (d=1 mod 4, because n=1 mod 4 and t odd).
For d=1 interpret the Jacobi symbol as 1.

Heath-Brown's quadratic large sieve for odd squarefree m,k states
for every eta>0,

    sum_{m<=M}^* |sum_{k<=N}^* a_k (k/m)|^2
      <<_eta (MN)^eta (M+N) sum_k |a_k|^2.

Take M=floor(3X/2), N=floor X, a_k=1_{k in P'}. If K distinct d
are eligible, then K(|P'|-1)^2 <<_eta X^(1+2eta)|P'|.
PNT gives |P'| >> X/log X, so K <<_eta X^(2eta) log X.
Set eta=epsilon/4 and absorb log X in X^(epsilon/2).
The geometric summation proves the squarefree-degree conclusion.

Source: D. R. Heath-Brown, "A mean value estimate for real character
sums", Acta Arithmetica 72 (1995), 235--275, Theorem 1. The exact
inequality is also restated in section 1 of
https://arxiv.org/abs/2505.09637 .
The ordinary additive-sieve result above does not rely on this
stronger theorem.

## 4. Fixed kernels and conditional nonsquare degrees

Fix a squarefree d>1 with d=1 mod 4. The character chi_d(p)=(d/p)
is a nonprincipal primitive real character of conductor d. PNT in
fixed arithmetic progressions supplies a prime p in (n/2,n) with
chi_d(p)=-1 for all sufficiently large n=d t^2. Such p>t, so
(d/p)=(n/p), and (1) excludes the degree. This is unconditional for
each fixed nonsquare kernel (the threshold depends on d).

Under Dirichlet GRH the uniform estimate
sum_{p<=x} chi_d(p) log p = O(sqrt(x) log^2(2dx)) for nonprincipal
primitive characters, with an absolute implied constant, gives the
same conclusion uniformly for all sufficiently large nonsquare n:
d<=n, the character-weighted prime sum on (n/2,n) is
O(sqrt(n) log^2 n)=o(n), whereas PNT gives total prime weight
asymptotic to n/2. At most one prime divides d in that interval,
with weight O(log n). Hence not all remaining prime signs can be +1.
For the standard GRH estimate see Lemma 2.1 of
https://arxiv.org/abs/2104.09909 .
No explicit threshold is claimed, so the finite experiment below
does not close a GRH-conditional gap to infinity.

The all-square-degree case is a genuine obstruction to this route:
every prime in the monomial band makes n a local square. The next
leading-digit case A mod p = X^q + X^(2q)/2, for 2q<=n<3q and
p odd, p>2, yields for odd n the norm residue (2^n+1)/(3*2^(n-1))
when p!=3 (by the product over nth roots except 1; valid also
with multiplicities). Its rational square class is (2^n+1)/3,
which for odd n>=3 is not a rational square (2^n+1=3y^2 is
impossible mod 8 for integer y). However the conductor of its
squarefree part is not bounded by a polynomial in n by this
argument, so the preceding GRH estimate cannot simply be applied
at prime scale n. No uniform prime existence claim for this next
band is made. This identifies a precise remaining obstacle for
square degrees, rather than an invalid extension of (1).

## 5. Exact finite checks

Run from repository root:
    python3 Yamamura/Research/degree_dependent_square_sieve.py

Python 3.13.5, SymPy 1.14.0. The script uses exact integer modular
arithmetic and SymPy exact rational discriminants. No floating-point
prime tests, no probabilistic square tests. It independently checks
the monomial norm via quotient multiplication determinants and
compares actual rational discriminant local classes. It scans all
non-square n=1 mod 4 from 5 through 10^7 using only (1), by common
prime bands followed by individual checks. Square n are covered
separately by the general #2 criterion, independently implemented
as a determinant on the quotient by H rather than a Euclidean
resultant. Zero norms yield no witness.

Observed:
- 202 monomial determinant checks (21 ramified, 36 higher prime
  powers), 57 exact rational discriminant local comparisons (33
  nonsquare).
- All 2,498,419 nonsquare degrees in the stated range witnessed;
  232 shared p^2 band tests and 151 shared p band tests; no unmatched.
- All 1,580 square degrees in the stated range witnessed with odd
  primes <=73; 60 independent direct determinant comparisons.
- For X=10^7 the p^2-only band [X,3X/2] has 47 primes and 355
  survivors among 1,250,000 candidates, all of them squares.
- Whole script 5.69 seconds, peak RSS 187444 KB on the local run.

Thus every n=1 mod 4, 5<=n<=10^7 has a finite local certificate,
conditional only on the elementary resultant identity and the
published Galois reduction for the group conclusion. These are
reproducible computations, not formal certificates or a proof
of the infinite claim.

## 6. Formal handoff and remaining obligations

Lean 4.36 / Mathlib and standard repository checks: NOT RUN, because
lean/lake/elan are absent. No declarations or graph edges claimed.
First formal goal: if p is odd prime and p^e<=n<2p^e, e>=1, the
p-integral reduction of p^e F_n is X^(p^e). Next prove resultant
commutes with reduction and Res(G_n,X^q)=1 for odd n, then prove
the unit-square equivalence (1). The analytic bounds also require
PNT and large sieve statements; none have been imported as axioms.
Next commands in a Lean-equipped checkout:
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
A full solution still requires all surviving degrees, especially
square degrees in the third dyadic quarter, and a uniform argument
for the nonsquare residual set without GRH. The fixed-prime
obstruction in #5--#9 does not affect this varying-prime sieve,
but neither does the sieve resolve that obstruction.
