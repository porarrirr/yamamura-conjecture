# Common local witnesses for exponential-polynomial degree sequences

Refs #1 (target, exploration), #2, #51, #92. Primary role: mathematical research. No target/graph/route changes. Candidate, Lean NOT RUN.

## Claim

Fix any finite list of families N_i(t)=c_i product_j b_ij^(P_ij(t)), with c_i positive odd, b_ij>1 odd integers, P_ij in Z[T] eventually nonnegative, and at least one nonconstant P_ij for each i. For each family prescribe a progression t=a_i+M_i u (M_i>=1), and choose a seed t_i on that progression beyond the nonnegative-exponent threshold with N_i(t_i)>=5 and N_i(t_i)=1 mod 4. (If the progression is eventually entirely 3 mod 4, its degrees are already covered by the published result.) Then there is a single reduced arithmetic progression of odd primes of positive relative prime density such that **each** prime p>3 in it gives a subset of positive natural density and bounded gaps in u on each prescribed progression on which disc(F_{N_i(t)}) is a nonsquare in Q_p. The same p serves every family; the witnessing indices need not coincide between different families.

In particular arbitrary fixed products of odd bases with polynomial exponents (e.g. square degrees 9*25^(t^2+t), or 9*121^t*9^(t^2)) have bounded gaps of solved indices, even within any prescribed exponent progression. This extends #51's pure-power result. The list can include all finitely many residue classes of a fixed modulus, with their own seeds. The theorem makes no pointwise coverage claim.

## Exact second-band certificate

For n>=5 with n=1 mod 4, p>3 prime, p not dividing n, and 2p^e<=n<3p^e, e>=1, let G_n=1+X+...+X^(n-1), A=p^e F_n. The published discriminant identity is D_n=n Res(G_n,F_n) (Cullinan–Gajek-Leonard, INTEGERS 25 (2025) A39, equation (2); arXiv:2401.14138). The normalization A is p-integral and reduces to (X+X^2/2)^(p^e). Monic resultant reduction and multiplicativity yield
Res(G_n,A) = 2^(-(n-1)) (1+2^n)/3 mod p,
since Res(G_n,X)=1 and G_n(-2)=(1+2^n)/3. Frobenius powers act trivially on F_p. Therefore if
chi_p(n(2^n+1)/3)=-1,
then the normalized discriminant p^(e(n-1)) D_n is a p-adic unit with nonsquare residue. As e(n-1) is even, D_n is not a square in Q_p. This recovers the algebraic criterion used in #51 and #92.

## A common progression of primes by reciprocity

For each selected seed s_i=N_i(t_i), set A_i=s_i(2^(s_i)+1)/3, a positive odd integer. Because s_i=1 mod4 and s_i>=5, A_i=3 mod4. Let R be the odd radical of the product of all A_i, c_i and b_ij. Choose primes
p=1 mod4, p=-1 mod R.
The Chinese remainder theorem gives one reduced class modulo 4R; Dirichlet's theorem gives infinitely many primes and the prime number theorem in arithmetic progressions gives relative prime density 1/phi(4R). Exclude p<=3. Every such p is coprime to every N_i(t) and gcd(b_ij,p-1)=1 (since each odd prime dividing b_ij divides R and p-1=-2 modulo that prime). Furthermore for each seed,
(A_i/p) = product_{ell|A_i} (p/ell)^v_ell(A_i)
        = product_{ell|A_i} (-1/ell)^v_ell(A_i)
        = (-1)^((A_i-1)/2) = -1,
using p=1 mod4. This avoids any prime factorization requirement for existence: one may use the full odd product in place of R, yielding a possibly smaller positive density. It also avoids any need to prove independence of the seed squareclasses; all are 3 mod4, so all signs -1 are consistent.

## Period and polynomial rotations

Take T_i=lcm(M_i,2, ord_{p(p-1)}(b_ij) over j). These orders exist by the preceding coprimality. Restrict to t=t_i+T_i v, v>=0. Integer-polynomial substitution preserves exponents modulo these orders, so N_i(t)=s_i mod p(p-1). As 3 is invertible mod p and 2 has order dividing p-1, the second-band character equals the seed character -1. Since T_i is even, the degree stays 1 mod4.

The p-leading-band condition becomes {log_p N_i(t)} in I=[log_p 2, log_p 3), once N_i(t)>=p. This is a polynomial Q(v) in v of positive degree d. Its leading coefficient equals T_i^d log_p B, where B is the integer product of b_ij raised to the leading coefficients of those P_ij of degree d. Those coefficients are positive by eventual nonnegativity, so B>1, and p is coprime to B. Thus log_p B is irrational (otherwise a positive power of B would equal a positive power of p). By Weyl's polynomial equidistribution theorem, the returns have density |I|=log(3/2)/log p in v, and the exhibited subset has density (M_i/T_i)|I| in u.

For bounded gaps, the needed stronger statement is uniform in the initial integer v. Here is the standard van der Corput induction. Fix a real irrational leading coefficient alpha and degree d. For each nonzero integer h, the average of exp(2*pi*i*h*Q(v)) over v=1,...,L tends to zero uniformly in the lower coefficients of Q. For d=1, this is the geometric-series bound independent of the constant. For d>1, the van der Corput inequality with a fixed shift cutoff H bounds the squared modulus by O(1/H) plus a weighted sum of correlation averages for shifts 1<=r<H (plus O(H/L)). Each differenced polynomial has fixed irrational leading coefficient d*r*alpha and degree d-1; the induction hypothesis makes each correlation tend uniformly to zero. First let L tend to infinity with H fixed, then H tend to infinity. This proves the uniform exponential-sum limit. Choose a nonnegative continuous periodic function supported strictly inside I with positive integral and approximate it uniformly by a trigonometric polynomial. The preceding limits imply every sufficiently long block has positive average of that function, uniformly in the starting integer v (translation changes only lower coefficients). Consequently every such block contains a witness. The induced return gaps in u are bounded by a finite multiple of T_i/M_i. No rational independence of logarithms of distinct primes is assumed.

## Exact replay and a falsified shortcut

Run python3 Yamamura/Research/exponential_polynomial_shared_witness.py (standard library). The shared prime 29 is verified on four polynomial-exponent families, with 84 exact index checks on period-3 subprogressions and 12 band-2 hits (no floating-point band decisions). Their bases are squares, so fixing N mod p-1 is enough: the ratio N/s is a nonzero square mod p. The full multiplicative period is needed in general. Counterexample to dropping N mod p: at p=29, N(t)=5*85^t, the base 85 is 1 mod 28 but a quadratic nonresidue mod 29; t=15 lies in band 2 with e=20 and has square character, while t=12 lies in band 2 with e=16 and has nonsquare character. This refutes the shortcut, not the conjecture. For seeds 5 and 9 and bases 3,5,11, the progression 6269 mod12540 gives 29 prime checks among its first 100 terms; all satisfy both reciprocity and coprimality conditions.

## Remaining obstruction and handoff

The prime progression is constructed from fixed seed values, not from a prescribed target degree. For a fixed n, finding p in the required band means p lies in ((n/3)^(1/e),(n/2)^(1/e)] for some e>=1. Dirichlet/PNT in a seed-dependent progression gives no such bound; its modulus may grow exponentially with n. Thus this proof cannot cover each specified exponent, much less all n. Uniform Weyl returns do not imply density one or eliminate individual failures. In particular no joint independence of reciprocal logarithms is assumed. The next substantive route would need a pointwise local witness estimate, or a separate arithmetic exclusion of the residual cyclotomic norm squareclasses.

Lean/lake/elan unavailable in local runtime; Lean verification, cache and repository harness NOT RUN. First formal obligation: the shared-prime residue lemma via quadratic reciprocity plus CRT, then polynomial congruence and uniform Weyl returns. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No formal graph declaration claimed.
