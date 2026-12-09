# Uniform counting of singular primes in a fixed first-power band

Role: mathematical research. Target node / exploration; refs #1, #2, #75, #93, #103. No selected route or graph change. Candidate prose proof; Lean not run. Related PRs address exterior norms under coprimality or short-offset character formulas. The count below instead works for arbitrary odd degrees and all nonramified primes in each fixed band, without imposing gcd(n,p-1)=1.

## Statement

Fix m>=2. Let n be odd, n>(m+1)^2, and let I=(n/(m+1), n/m]. Write G_n=(X^n-1)/(X-1), H_m=sum_{j=1}^m X^j/j, C=lcm(1,...,m), h=C H_m/X, B=h(1)>1, L=n/(m+1). Define S_m(n) as the primes p in I, p not dividing n, for which Res(G_n,H_m) vanishes mod p (rational denominators are invertible). Then

|S_m(n)| <= sum_{d|n,d>1} min( phi(d) log B/log L,
    (1+|I|/d) sum_{f=1}^{m-1} gcd-root-count(d,f) ),

where gcd-root-count(d,f)= product_{q^a||d} gcd(f,phi(q^a)), because d is odd. In particular, for every epsilon>0, |S_m(n)|=O_{m,epsilon}(n^{1/2+epsilon}), uniformly in n. The ramified p in I add at most one prime. Thus the fraction of primes in I with nonsingular normalized resultant tends to one, uniformly as n tends to infinity through odd integers (PNT for a fixed-ratio interval).

For n=q^2 with q odd prime, the more explicit bound is

|S_m(q^2)| <= (q-1) log B/log(q^2/(m+1))
    + sum_{f=3,...,m-1; f|q(q-1)} phi(f).

In particular the primitive order q^2 cannot occur at all for m=2,3. For any odd prime q and n=q^{2a}, a>=1, there is the bound O_m(q^a/log n + q^a/q), with a uniform constant for n>(m+1)^2.

## Proof

Since p>L>sqrt(n)>m, p^2>n, so the only terms in p F_n surviving mod p have index jp for 1<=j<=m. Hence p F_n = H_m(X)^p mod p by Frobenius. For p not dividing n, X^n-1 is separable and 1 is not a root of G_n. Any common root alpha of G_n and H_m has exact order d>1 dividing n, and is a root of h. Its finite-field degree f=ord_d(p) is at most deg h=m-1. Therefore p^f=1 mod d.

For each d>1 put R_d=Res(Phi_d,h) in Z. The coefficients of h are strictly positive decreasing (C, C/2,...,C/m), hence by Enestrom-Kakeya all complex roots have absolute value >= min_{j<m} (j+1)/j>1. Thus R_d is nonzero. Direct product over primitive complex roots of unity gives |R_d|<= B^{phi(d)}. Every p supporting order d divides R_d, by reduction of the monic cyclotomic polynomial (p does not divide d). If there are k such primes, their product divides |R_d|, and each is >L. Consequently k<=phi(d)log B/log L. This argument does not assume that valuations are one.

Independently, for a fixed f the residues p mod d satisfying p^f=1 are exactly the f-torsion in (Z/dZ)^*, of size product_{q^a||d} gcd(f,phi(q^a)), by CRT and cyclicity of units modulo odd prime powers. Each residue occurs at most floor(|I|/d)+1 times in I. Union over f, then over d, proves the displayed bound; overcounting is harmless. Split at d=sqrt(n): for small d, use phi(d)<=sqrt(n); for large d, use |I|<=n and d<=n, so 1+|I|/d<=2sqrt(n). The residue-count sum is at most (m-1)^{omega(n)+1}. Since tau(n) and any fixed A^{omega(n)} are O_epsilon(n^epsilon) (split prime factors at a fixed cutoff; absorb finitely many small primes and their exponents), the claimed asymptotic follows, allocating epsilon between the two bounds. The one ramified prime claim follows from p>sqrt(n). PNT yields # primes in I asymptotic to n/(m(m+1)log n).

For q^2, d=q or q^2. The first term follows from phi(q)=q-1. For d=q^2, p is itself a residue between 1 and q^2/2, so there is at most one possible prime per residue, and exact order f=1 or 2 would force p=1 or p=q^2-1, neither in I. The unit group modulo q^2 is cyclic, so the number of residues of exact order f is phi(f) if f divides q(q-1), zero otherwise. This proves the explicit estimate and primitive exclusion. For q^{2a}, sum phi(q^j) for j<=a to get q^a-1. For j>a the number of roots of p^f=1 mod q^j is at most f, and 1+|I|/q^j<=2q^{2a-j}. Summing the geometric series over j=a+1,...,2a gives <=2 q^a/(q-1). Summing f<=m-1 gives the stated uniform bound.

## Connection and exact remaining obstacle

If n=1 mod 4, the paper's discriminant formula gives p^{n-1}disc(F_n)=n Res(G_n,p F_n). The multiplier p^{n-1} is a rational square. At any p in the band outside S_m(n) and p not dividing n, this is a p-adic unit with quadratic character equal to that of n Res(G_n,H_m) mod p (Frobenius has odd exponent p). Thus almost every prime in each fixed band is *eligible for a unit-squareclass test*, pointwise in n, even for square n. This is not a bound on the number passing the test. In particular one cannot infer that half the eligible primes are nonresidues, or claim global nonsquareness. A uniform lower bound for nonresidue primes on such a moving interval (or another way to obtain at least one) remains the principal mathematical goal.

The proof uses integer norm height and residue-order restrictions, not a prime-selection heuristic. The fixed-band restriction is essential: constants depend on m, and no uniform growing-m claim is made.

## Exact audit

Python 3.13.5, standard library only. Replay `python3 Yamamura/Research/check_uniform_fixed_band_singular.py --limit 1201 --max-m 7`. In the local run all 24,090 eligible (m,n,p) pairs with 2<=m<=7 and odd (m+1)^2<n<=1201 were checked, including 237 prime-square pairs. 284 singular pairs and 290 positive exact-order checks. Recover exact-order gcd degrees by divisor subtraction; check f divides each positive degree and the integer-only height inequality L_floor^k<=B^phi(d). No primitive q^2 singularity in bands 2,3. Per-band maximum singular counts: (2,2),(3,2),(4,2),(5,1),(6,2),(7,2). The audit checks finite evidence only, not the asymptotic statement.

Lean/lake/elan unavailable locally. Cache, standard tests, verifier not run. First formal goal: for odd d, p coprime d, the degree of the minimal polynomial of a primitive d-th root over F_p equals ord_d(p), hence any common root of h and Phi_d forces p^f=1 mod d with f<=m-1. Then resultant reduction, complex norm bound and CRT root count; the asymptotic corollary additionally needs divisor-growth bounds and PNT. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No claim of Lean proof.
