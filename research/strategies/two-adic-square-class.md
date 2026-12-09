# A dyadic square-class formula for odd degrees

Refs #1, complementary to #2. Role: mathematical research. Status: the abstract mod-8 principal-minor determinant expansion, cyclic-shift trace/diagonal/sign facts, sparse cyclic zero-diagonal expansion, and finite ZMod 8 residue exclusions are now formalized; the geometric-quotient trace formula, exact coefficient truncation, and resultant connection remain proof candidates. Base main 00c744462ecc6345bdaab4d24841d3acf07b9029.

Let n >= 9 be odd, Q=2^e <= n < 2Q, and G_n=1+X+...+X^(n-1). Define A=Q F_n in Z_(2)[X], R=Res(G_n,A). The claim is

| range of n/Q | R mod 8 |
| --- | --- |
| [1,5/4) | 3 |
| [5/4,3/2) | 7 |
| [3/2,7/4) | 1 |
| [7/4,2) | 5 |

In particular R is a 2-adic unit. For n=1 mod 4, disc(F_n)=n R/Q^(n-1), using equation (2) of [Cullinan--Gajek-Leonard, 2025](https://math.colgate.edu/~integers/z39/z39.pdf). Its 2-adic valuation is even and its normalized unit is nR. Consequently the discriminant is nonsquare whenever nR != 1 mod 8. Conversely nR=1 mod 8 means it is a square in Q_2 (not necessarily in Q). The odd square degrees are proved nonsquare by this argument except those with 3Q/2 <= n < 7Q/4. The published alternating-group containment then gives the target Galois group in the covered degrees.

## Proof

Work over B=Z_(2)[X]/(G_n), free of rank n-1. Write x for the class of X. Since x^n=1, x is invertible; multiplication by x^j is denoted M_j, also for negative j. Its determinant is 1: the constant term of the monic G_n is 1 and n-1 is even. Its trace is n-1 if n divides j, and -1 otherwise. Indeed after extending scalars to C its eigenvalues are the j-th powers of the nontrivial n-th roots of unity. This trace identity also holds over the integer localization.

The resultant R is the determinant of multiplication by A on B (G_n is monic). Since Q>=8, the constant term Q vanishes modulo 8. Terms Q/k with v_2(k)<=e-3 vanish modulo 8; those with k=Q, k=Q/2 or 3Q/2, or k=jQ/4 for odd j, have the following contributions after multiplying by x^(-Q):
   
    x^(-Q) A = 1 + 2 b + 4 c  (mod 8)
    b = x^(-Q/2) + 3 I x^(Q/2),
    c = sum_{j odd, 1<=j<=4n/Q} x^((j-4)Q/4),

where I is 1 if n>=3Q/2 and 0 otherwise. Here 1/3=3 mod 4 and every odd inverse is 1 mod 2. Since n is odd and Q<=n<2Q, the only k with v_2(k)=e is Q. The exponents in c are nonzero with absolute value < n. Thus tr(M_c)=-h, with h=2,3,3,4 in the four intervals.

For square matrices U=M_b and V=M_c, determinant expansion by principal minors gives

    det(1+2U+4V) = 1 + 2 tr(U) + 4 (tr(V)+e_2(U)) (mod 8),

where e_2 is the sum of principal two-by-two minors, and 2e_2(U)=tr(U)^2-tr(U^2). Compute the latter identity exactly before reduction modulo 8; no division by 2 modulo 8 is needed. The Lean 4.36 module `Yamamura.Research.Mod8DeterminantExpansion` kernel-checks this principal-minor expansion in `ZMod 8` through `det_one_add_two_smul_add_four_smul_zmod8`; `Yamamura.Research.CyclicShift` verifies cyclic-shift trace/diagonal/sign facts, although not yet the rank `n-1` geometric-quotient trace formula.

If I=0, tr U=-1 and tr U^2=-1, so e_2(U)=1. If I=1, U=M_{-Q/2}+3M_{Q/2}; tr U=-4 and tr U^2=-10+6(n-1), so e_2(U)=16-3n, odd. In both cases e_2(U)=1 mod 2. Thus R = 1+2tr U+4(1-h) mod 8, yielding respectively 3,7,1,5. This proves the formula.

For n=1 mod 4 the residual classes not discharged by this criterion are exactly (i) third interval with n=1 mod 8 and (ii) fourth interval with n=5 mod 8. For an odd square n only (i) is possible. For complete dyadic blocks Q<=n<2Q with Q>=8, the criterion covers exactly 3/4 of the n=1 mod 4 degrees when Q>=32; the four intervals have equal numbers of each residue mod 8. This is a blockwise statement, not a claim of a natural density among all cutoff values.

## Independent check

The accompanying Python code builds the actual multiplication matrix in the basis 1,x,...,x^(n-2), using x^n=1 and x^(n-1)=-sum_{i=0}^{n-2}x^i. It computes the determinant in Z/8 by elimination with unit pivots, independently of the trace calculation.

Command: python3 Yamamura/Research/two_adic_check.py 257
Python 3.13.5, 125 odd degrees 9..257, 7 square degrees, all matched (four interval counts 32,31,31,31). Wall time approximately 2.17s in the available container. The separate formula-only count for n<=1000000 gives 190534/249998 degrees n=1 mod 4 with n>=9 and 378/499 odd square degrees n>=9. These counts describe this criterion alone, not new finite determinant checks or formal proof.

## Next mathematical steps

The companion failure note proves that no fixed finite prime set, even allowing exact p-adic square testing rather than just residues, can suffice. Therefore a growing prime range or a global argument is necessary. One concrete growing-prime subproblem: for odd square n and primes n/3<p<n/2 with p not dividing n, p>=3, the polynomial p F_n reduces modulo p to X^p + X^(2p)/2. In the quotient by G_n, the resultant of this polynomial has square class G_n(-2)=(2^n+1)/3 modulo p, because Frobenius and the even exponent n-1 remove the scalar factor and Res(G_n,X)=1. Thus a prime in this interval at which (2^n+1)/3 is a nonzero quadratic nonresidue is a sufficient witness. This is only a sufficient condition; no uniform existence theorem is asserted.

## Handoff

The mod-8 principal-minor determinant expansion, cyclic-shift foundations, and ZMod 8 residue exclusions have been formalized and verified locally. The first remaining Lean goal is the trace of the multiplication operator by x^j on the monic geometric polynomial quotient, or equivalently its explicit matrix on Fin (n-1). Then formalize the exact coefficient truncation and connect the resultant; the Galois implication still needs the literature containment theorem formalized. Repository test and verifier results are recorded in the PR. No changes to Target, Result, or selected route.
