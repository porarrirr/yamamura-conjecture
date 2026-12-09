# Explicit dyadic square class and obstruction to finite-prime coverage

Refs #1 and #2. Role: refutation research (of the fixed-prime auxiliary route, not of Yamamura's conjecture). Base main: `00c744462ecc6345bdaab4d24841d3acf07b9029`. The zero-diagonal quadratic coefficient in the mod-8 determinant expansion is now Lean-verified; the resultant multiplication-matrix identity, cyclic specialization, and simultaneous approximation argument remain mathematical proof candidates. Target unchanged.

## 1. Dyadic criterion

Write D_n=disc(F_n), G_n=1+X+...+X^(n-1). Use the published identity D_n=(-1)^(n(n-1)/2)n Res(G_n,F_n) (Cullinan–Gajek-Leonard 2025, equation (2)). Suppose n>=9, n=1 mod 4, and t=2^a<=n<2t (so a>=3). Set A=t F_n in Z_(2)[X] and R=Res(G_n,A). Then D_n=t^(-(n-1)) nR, and t^(n-1) is a rational square.

**Proposition.** R is odd in Z_(2) and, with half-open intervals,

| n/t | R mod 8 | nR mod 8 |
|---|---|---|
| [1,5/4) | 3 | 3n |
| [5/4,3/2) | 7 | 7n |
| [3/2,7/4) | 1 | n |
| [7/4,2) | 5 | 5n |

Consequently D_n is a square in Q_2 iff the last column is 1 modulo 8. In particular the lower half of every dyadic block is settled (n=1 mod 4); for odd square n>=9 exactly the third quarter is locally square.

Proof. Work in B=(Z/8Z)[X]/(X^n-1), with cyclic basis 1,X,...,X^(n-1). Multiplication by X is a cyclic shift of determinant +1 because n is odd. Let M be multiplication by X^(-t) A=1+2C; here C can be defined over Z_(2) before reducing modulo 8. The coefficient of X^0 in C is zero, since k=t is the unique k in [0,n] with k-t=0 mod n, and its normalized coefficient is 1. Thus the multiplication matrix of C has zero diagonal. Modulo 2, C=X^(-t/2)+b X^(t/2), where b=1 if n>=3t/2 and 0 otherwise: the only k other than t with v_2(k)=a-1 are t/2 and 3t/2. In the determinant expansion of I+2 mult(C) modulo 8, the linear term vanishes and terms of order >=3 vanish. The quadratic term is -4 times the sum of products of pairs of opposite off-diagonal entries. The Lean 4.36 module `Yamamura.Research.Mod8DeterminantExpansion` kernel-checks this step abstractly: `det_one_add_two_smul_zmod8_of_diag_zero` states `det(I+2M)=1-4` times the sum of opposite off-diagonal entry products for every zero-diagonal matrix `M` over `ZMod 8`. Modulo 2, no pairs occur if b=0; if b=1 the unordered pairs {i,i+t/2 mod n} are exactly n distinct pairs (since 0<t/2<n and n is odd). Thus det(M)=1-4b mod 8. The same determinant is Res(X^n-1,A) mod 8, since multiplication by X^t has determinant 1. This also follows from the standard determinant definition of the monic resultant.

Since X^n-1=(X-1)G_n, multiplicativity of the resultant gives Res(X^n-1,A)=A(1)R. The only contributions to A(1) mod 8 are:
* k=t: 1;
* k=t/2 and (when present) 3t/2: respectively 2 and 6;
* k=j t/4 with odd j=1,3,5,7 and k<=n: each contributes 4;
* all other terms, including the constant t, vanish.
The counts of the last nonzero class are 2,3,3,4 in the four intervals. Hence A(1)=3,7,5,1 mod 8 respectively. All are units, and each is its own inverse mod 8. Dividing 1-4b by these values proves the table. The standard Q_2 square criterion for a unit (residue 1 mod 8) now gives the assertion. For completeness sufficiency follows by lifting odd square roots mod 2^r: replacing x by x+2^(r-1) changes x^2 by 2^r mod 2^(r+1) for r>=3, and the corrections converge in Z_2. Necessity follows from the square of an odd integer modulo 8.

## 2. No fixed finite set of local places can settle the conjecture

**Theorem candidate (complete mathematical argument below, Lean not run).** For every finite set S of rational primes there are infinitely many odd square degrees n>1 such that D_n is a nonzero square in Q_p for every p in S, and D_n>0. This refutes the auxiliary assertion that there exists a fixed finite S detecting nonsquareness at all n>1. It does NOT refute Yamamura's conjecture: the missing detecting prime can vary with n.

Proof. Enlarge S by 2. Let L=max_{p in S} log p and choose delta>0 so small that (8/5) exp(±2 delta) lies strictly between 3/2 and 7/4. Partition the unit cube with coordinates indexed by S into finitely many half-open boxes of side length at most delta/L. For infinitely many distinct nonnegative integers k, the tuple of fractional parts (k/log p) lies in one box. Fix one such k0; take k tending to infinity in that box and T=k-k0. For each p, the difference of the fractional parts gives an integer e_p with |T-e_p log p|<=delta. All e_p tend to infinity. Choose an odd positive integer m nearest exp((T+log(8/5))/2), and put n=m^2. Then log n=T+log(8/5)+o(1), so for all sufficiently large k, simultaneously
    3/2 < n/p^(e_p) < 7/4.
In particular q_p=p^(e_p) is the largest p-power <=n, and n<2q_p for every p. The sequence of n is unbounded, giving infinitely many distinct odd squares.

For odd p, q=q_p and A_p=q F_n is p-integral. As n<2q, the only k<=n with v_p(k)=e_p is k=q, so A_p reduces to X^q modulo p (the constant q reduces to zero). Because G_n is monic and G_n(0)=1, Res(G_n,X)=(-1)^(n-1)=1, and hence Res(G_n,A_p) reduces to 1, even if G_n has repeated roots modulo p. This resultant is a p-adic unit square by Hensel lifting (the polynomial Y^2-R has root 1 mod p with nonzero derivative). Since n is an odd square, n=1 mod 8, and n q^(-(n-1)) is a rational square. The discriminant formula therefore shows D_n is a nonzero square in Q_p. At 2, the third quarter of the table gives nR=1 mod 8, so D_n is a nonzero square in Q_2. Finally the nontrivial complex n-th roots of unity are conjugate pairs; D_n=n times the product of |F_n(theta)|^2, which is strictly positive since the above unit calculation ensures nonzero. This proves the assertion.

The theorem rules out any uniformly bounded prime witness strategy, even using exact local square classes and the real place rather than just the first-order test of #2. It does not rule out a bound growing with n, variable primes, or global arguments. The approximation proof needs no assertion about rational independence of logarithms.

## 3. Reproducible independent checks

`python3 Yamamura/Research/dyadic_squareclass.py 257` computes the determinant directly modulo 8 for every n=9,13,...,257 (63 checks), using the (n-1)-dimensional quotient by G_n and unit-pivot Gaussian elimination, not the cyclic determinant proof. All matched: band counts 17,15,16,15. The explicit table yields 1,987 nonsquare cases out of the 2,499 degrees 9,13,...,10001; 39 of 49 odd-square degrees covered. These counts use the table, not independent determinants at every degree. Among odd m<1,000,000, the search finds n=28561=169^2 simultaneously locally square at 2,3,5,7,11,13, with largest powers respectively 16384,19683,15625,16807,14641,28561. This is NOT a counterexample to Yamamura.

Run environment: Python 3 (see version in PR), exact integer arithmetic. The quadratic coefficient in det(I+2C) has now been formalized and compiled in `Yamamura.Research.Mod8DeterminantExpansion`; repository test and verifier results are recorded in the PR. The first remaining formalization goal is the monic-resultant multiplication-matrix identity over Z/8 and its cyclic specialization. The simultaneous approximation argument is independent of the determinant implementation and is not yet Lean-verified.

Next mathematical direction: exploit primes that vary with n, or derive a global obstruction to rational squareness not limited to a fixed set of local places. The theorem shows that expanding a fixed prime list indefinitely without a bound depending on n cannot by itself prove the conjecture. Existing alternating-group containment and the formal reduction remain separate obligations.
