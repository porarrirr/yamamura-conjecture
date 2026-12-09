# Uniform small squarefree kernels and a power saving for nonsquare degrees

Refs #1, #2, #16; target node, exploration. Primary role: mathematical research. This is a proof candidate using published analytic theorems, with the monomial resultant computation Lean verified but the analytic theorem not formalized or completely resolved. No change to Target or active route.

## Claim

There are absolute effective constants delta>0 and N0 such that if n>=N0, n=1 mod 4 and n=d t^2 with d odd squarefree, 1<d<=n^delta, then disc(F_n) is not a rational square. Consequently, for some absolute eta>0, the number of nonsquare degrees n<=Y at which Yamamura's conjecture can fail is O(Y^(1/2-eta)), unconditionally in ordinary mathematics, using the published alternating containment. This strengthens #16's fixed-kernel assertion and its O_epsilon(Y^epsilon) bound on distinct exceptional kernels. It does not exclude the remaining nonsquare degrees or square degrees.

## Local input (independent derivation)

For an odd prime n/2<p<=n, let G=F_n'=1+X+...+X^(n-1). The polynomial pF_n is p-integral, and modulo p is exactly X^p: the only denominator divisible by p is k=p. Since G is monic with constant 1, Res(G,pF_n) is a unit congruent to Res(G,X^p)=1 for odd n (including if p|n). The even-sign monomial resultant step is kernel-checked in `Yamamura.Research.MonomialResultant`; coefficient reduction of `pF_n` is not. For n=1 mod4,
D_n=disc(F_n)=n p^(-(n-1)) Res(G,pF_n).
The resultant unit is a square in Q_p by Hensel, so D_n and n have the same square class there. This is the e=1 monomial case of #16. If n=d t^2, p>t for n>=5, so for p not dividing d, (d/p)=-1 gives a local nonsquare. The sign in the discriminant formula is + and the power of p is even.

## Uniform prime nonresidue theorem

Use Thorner--Zaman, Refinements to the prime number theorem for arithmetic progressions, Theorem 1.1, arXiv:2108.10878v2 (https://arxiv.org/pdf/2108.10878), not merely a least-prime theorem (which does not give a lower endpoint).

Let x=n, h=x/2, q=d, chi=(./d), a nonprincipal real character of (Z/dZ)^*. Since d=1 mod4, quadratic reciprocity gives chi(p)=(d/p) for odd p coprime to d. If the possible exceptional character chi1 modulo d in Theorem 1.1 exists, it is real and nonprincipal. Choose a unit a with chi(a)=-1 and also chi1(a)=-1. Such a exists: if chi1=chi, use any negative value of chi; otherwise the pair of distinct nontrivial characters surjects onto {+1,-1}^2 (a proper subgroup would force a trivial character or equality). Without an exceptional character just choose chi(a)=-1.

For this a the theorem's lambda is 1 absent an exceptional zero and otherwise
lambda= (1/h) integral_(x-h)^x (1+t^(beta1-1)) dt >=1.
Thus no ineffective Siegel lower bound or hypothesis on a possible exceptional zero is needed. With epsilon=1/37, the larger of the two theta exponents in Theorem 1.1 is 32/37, hence theta+epsilon<=33/37. If q<=x^delta and 0<delta<1/37, then lambda*h/phi(q)>=x^(1-delta)/2>=x^(33/37) for all sufficiently large x.

The relative error in Theorem 1.1 is bounded by
C exp(-c log x / [log q + O(1) + (log x)^(2/5)(log log x)^(1/5)])
where C,c>0 are absolute effective constants after fixing epsilon, since x/h=2. Choose delta sufficiently small that C exp(-c/(2 delta))<1/2. Then for x sufficiently large the denominator is at most 2 delta log x. The sum of log p over x/2<p<=x, p=a mod d is positive, so such a prime exists. It is odd and coprime to d. This proves the local nonsquare claim uniformly for d<=n^delta.

The choice delta is existential and effective via the constants in Thorner--Zaman, not a specified numerical exponent. In particular it would be wrong to claim delta=1/37 solely from the range condition: the error constant must also be controlled.

## Counting remaining nonsquare exceptions

Fix large X and I=[X,3X/2]. Let K(X) be the set of distinct odd squarefree kernels d of n in I with n=1 mod4 and D_n a rational square. By the monomial case for all primes in P=(3X/4,X], each such d satisfies (p/d)=1 except possibly one p dividing d (where it is zero). Indeed p>n/2, p<=n, p>t, and at most one such prime can divide d<=3X/2. The prime number theorem gives |P| >> X/log X.

Heath-Brown's quadratic large sieve (Theorem 1, Acta Arith. 72 (1995), 235–275, https://doi.org/10.4064/aa-72-3-235-275) with M=floor(3X/2), N=floor(X), coefficients 1 on P and 0 elsewhere gives for every u>0
|K(X)| (|P|-1)^2 <<_u X^(1+2u) |P|.
Consequently |K(X)| <<_epsilon X^epsilon for every epsilon>0, as in #16.

Exclude d=1 (square degrees). By the new uniform result each remaining d>X^delta when X>=N0. For each d, the number of n=d t^2 in I is at most sqrt(3X/(2d)) <= sqrt(3/2) X^(1/2-delta/2). Multiplying by the kernel bound with epsilon=delta/4 gives O(X^(1/2-delta/4)). Summing geometric intervals yields the announced power saving with eta=delta/4. With the literature's results for n not 1 mod4 and Gal containment (Cullinan--Gajek-Leonard, INTEGERS 25 (2025), A39, https://math.colgate.edu/~integers/z39/z39.pdf), this bounds nonsquare-degree exceptions to the original target.

In particular all exceptions up to Y number at most the odd-square count (at most (sqrt(Y)+1)/2) plus O(Y^(1/2-eta)); this improves the O(sqrt(Y) log Y) count without making a claim about how many square degrees are exceptional.

## Independent exact finite checks and limitations

Run python3 Yamamura/Research/uniform_small_kernel.py (Python 3.13.5, SymPy 1.14.0). Actual run: 272 character pairs for all squarefree d=1 mod4, 5<=d<=401 and every real character indexed by a divisor of d, 78 exact rational discriminant local comparisons (41 nonsquare), 164 nonsquare degrees 5<=n<=20000, n=1 mod4, 1<d<=sqrt(n), each with an odd prime witness in (n/2,n]. Elapsed 3.17 seconds, peak RSS 131772 KiB. The finite tests do not prove the analytic estimates, do not assert the larger empirical kernel range for all n, and are not Lean certificates.

Lean/lake/elan unavailable and git clone failed with DNS resolution; standard repository harness not run. First formal goal: for monic G=F_n' and n/2<p<=n, show pF_n reduces to X^p over ZMod p and combine the now-formalized monomial resultant with the resulting unit square criterion. This is shared with #16; the new finite group lemma (two nontrivial real characters simultaneously negative) is elementary and separable, but Thorner–Zaman and the quadratic large sieve are substantial formalization obligations. Next run lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. The main mathematical obstruction is still square degrees (where the monomial local input is always square), and nonsquare kernels comparable to n remain not uniformly eliminated. A further avenue is improving the prime nonresidue interval range, not merely rerunning bounded-prime checks. No claim of full proof or refutation.
