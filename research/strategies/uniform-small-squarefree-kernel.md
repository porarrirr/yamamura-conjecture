# Uniform exclusion of small nonsquare kernels and a power saving for nonsquare exceptions

Refs #1 (target, exploration), #2, #16, #19. Primary role: mathematical research. Candidate prose proof; the even-sign monomial resultant step is Lean verified, while coefficient reduction and analytic inputs are not; no change to Target, active route or graph. The new point is uniformity in the squarefree kernel, not the already known leading-digit-one lemma or density-one conclusion.

## Exact statement

Write n=d t^2 with d positive squarefree. There exist absolute constants delta>0 and N0 such that if n>=N0 and 1<d<=n^delta then disc(F_n) is not a rational square. In particular Yamamura holds in this range by the published alternating-group containment. Moreover the number of nonsquare degrees n<=Y for which the published containment and our leading-digit-one test do not already establish the conjecture is O(Y^(1/2-eta)) for some absolute eta>0. Neither claim assumes GRH. These are qualitative absolute exponents; we do not claim a numerical delta, eta or N0.

## 1. Local lemma (independent verification of #19 specialization)

For n=1 mod 4, let p be an odd prime with n/2<p<n. Over Z_(p), set A=pF_n and G=1+X+...+X^(n-1)=F_n'. The only coefficient index divisible by p is p, so A reduces to X^p. As G is monic of even degree with constant 1, Res(G,A)=1 mod p, even without any separability hypothesis. The resultant computation `Res(f,X^q)=1` for constant coefficient 1 and even degree product is kernel-checked in `Yamamura.Research.MonomialResultant`; reduction of `pF_n` to `X^p` remains unformalized. The discriminant identity gives D_n=n p^(-(n-1)) Res(G,A). Thus D_n and n have exactly the same local square class in Q_p, since 1 mod p is a square by Hensel and n-1 is even. A prime p with (n/p)=-1 certifies nonsquareness.

When n=1 mod 4, t is odd and d=1 mod 4. If d>1 is squarefree then chi_d(a)=(a/d) is a nonprincipal primitive quadratic character modulo d; for odd p, quadratic reciprocity gives chi_d(p)=(d/p). If p is in (n/2,n), p cannot divide n or t, hence (n/p)=chi_d(p). Other residue classes are covered by the published result (Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, Proposition 1 and introduction, https://math.colgate.edu/~integers/z39/z39.pdf).

## 2. Uniform prime nonresidue lemma

Claim: for some absolute delta>0, every sufficiently large real X and every squarefree d=1 mod 4 with 1<d<=X^delta admit a prime p in (3X/4,X) with chi_d(p)=-1.

Analytic input: the quantitative Linnik theorem, a special case of Gallagher's theorem, as stated in Terry Tao, 254A Notes 7 (2015), Theorem 2, https://terrytao.wordpress.com/2015/02/22/254a-notes-7-linniks-theorem-on-primes-in-arithmetic-progressions/. For modulus q, reduced a, and x>=q^C with sufficiently large absolute C, it gives
    psi(x;q,a)=x/phi(q) [1 - E chi_*(a) x^(beta-1)/beta + O(exp(-c log(x)/log(q))+log(q)^2/q)].
Here E=0 without an exceptional zero and E=1 with one, beta in (0,1). In the exceptional case the exponential error given by the cited theorem is even smaller (after choosing the exceptional-zero cutoff sufficiently small). The constants are absolute. We only use an absolute-error estimate and never divide by 1-beta.

Multiply by chi_d(a) and sum over units with q=d. The constant term vanishes by character orthogonality. If the exceptional character is different from chi_d its contribution also vanishes; if it is chi_d its contribution has NEGATIVE sign. Thus
    S_d(x) = sum_{k<=x} Lambda(k) chi_d(k)
           = - I x^beta/beta + O(x [exp(-c log(x)/log(d))+log(d)^2/d]),
where I is 0 or 1. In particular in the difference at X and 3X/4 the exceptional contribution is nonpositive, not an obstruction.

Choose C large enough that the exponential error for x>=d^C is at most an arbitrarily small fixed constant, then choose d0 large enough to make the second error small. For 1<d<d0 use the ordinary PNT in fixed arithmetic progressions uniformly over this finite set. Choose delta=1/(2C). For d<=X^delta and large X, both endpoints are >=d^C. It follows uniformly that
    S_d(X)-S_d(3X/4) <= X/32
for sufficiently large X (any fixed bound below X/4 is enough).

If every prime in (3X/4,X) had chi_d(p)=1, ordinary PNT gives a sum of log p equal to X/4+o(X); no prime in the interval divides d for X large because delta<1. Contributions of higher prime powers, in either sign, are O(sqrt(X) log^2 X), and a possible endpoint prime at X changes the sum by at most log X. Hence S_d(X)-S_d(3X/4) would equal X/4+o(X), a contradiction. This proves the lemma. It is unconditional even in the presence of a Siegel zero.

Apply with X=n and the local lemma. This proves the first claim. For all n in [X,3X/2] the same common interval works: 3X/4>=n/2 and X<=n; all p are strictly interior.

## 3. Power saving for nonsquare exceptional degrees

Use the same common prime set P=(3X/4,X), K=|P| asymptotic to X/(4 log X). For n in [X,3X/2], n=1 mod 4, surviving all tests in P means chi_d(p)=1 for every p in P, since p cannot divide n. In particular |sum_{p in P}(p/d)|=K. The preceding uniform lemma forces d>X^delta for each surviving d>1.

Heath-Brown's quadratic large sieve (A mean value estimate for real character sums, Acta Arithmetica 72 (1995), 235–275, Theorem 1, DOI 10.4064/aa-72-3-235-275) gives for odd squarefree d<=3X/2 and a sequence supported on odd squarefree k<=X:
    sum_d |sum_k a_k (k/d)|^2 <<_epsilon (X^2)^epsilon X sum_k |a_k|^2.
Here take a_k=1 for k in P and 0 otherwise. If H is the number of distinct nonsquare surviving kernels on the block, H K^2 <<_epsilon X^(1+2epsilon) K. Thus H=O_rho(X^rho) for every rho>0, absorbing the logarithm. This is the same sparsity phenomenon as #16, with a different (linear-scale) common prime interval.

For each such d, the number of possible t with d t^2 in the block is at most sqrt(3X/(2d)), hence O(X^((1-delta)/2)). Consequently the number of nonsquare surviving n in the block is O_rho(X^(1/2-delta/2+rho)). Take rho=delta/4; summing geometric blocks gives O(Y^(1/2-delta/4)). Set eta=delta/4.

In particular, among the degrees surviving this particular test, genuine square degrees asymptotically dominate: there are (1/2)sqrt(Y)+O(1) odd squares and o(sqrt(Y)) surviving nonsquares. This does NOT claim that the actual counterexample set has any elements. It gives a power saving for the known test's residual nonsquares; the square-degree obstruction persists.

## 4. Finite arithmetic check and limitations

See Yamamura/Research/check_uniform_kernel.py, using exact modular exponentiation and Eratosthenes squarefree sieve. We tested 23 consecutive geometric integer blocks starting X=128 and covering [128,1454533], 884112 squarefree-kernel/block pairs (including d=1). Every block had precisely d=1 surviving the common prime-band nonresidue test, even when considering all d<=floor(3X/2) regardless of whether d occurs as a kernel in the block. This is a finite check only, not an analytic proof. Small controls: X=16 survivors [1,13,17], X=32 [1,5,33], X=64 [1,57]; thus we explicitly do not claim that every block from the origin has only d=1. Python 3.13.5, geometric scan 1.60s in the local container.

## 5. Handoff

Lean 4.36/Mathlib and repository harness NOT RUN: lean/lake/elan absent; git ls-remote failed DNS (Could not resolve host: github.com). No formal state asserted. First unresolved formal goal: coefficient reduction p F_n -> X^p over Z_(p)/p and combination with the now-formalized monomial resultant; then formalize the character-orthogonality subtraction with quantitative Linnik and quadratic large sieve as explicit dependencies (not new axioms in the target). Check Mathlib availability independently.

Replay: python3 Yamamura/Research/check_uniform_kernel.py
On a Lean checkout:
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining mathematical obstacle: eliminate surviving large nonsquare kernels (d>n^delta) and, separately, find a degree-dependent witness or global argument for all odd square degrees. No claim of complete solution or literature priority.
