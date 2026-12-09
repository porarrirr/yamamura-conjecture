# Stabilization of ramified harmonic square classes

Refs #1, #12, #15, #2. Primary role: mathematical research (exploration, target). Candidate proof; finite-field inverse-sum cancellation is Lean verified, while the mod-p² block identity and harmonic stabilization are not. The target and proof graph remain unchanged.

## Claim and scope

Let p>=5 be prime, d positive odd and p-free, c=floor(log_p d), m=floor(d/p^c), n=d p^a, a>=1, and suppose n=1 mod 4. Set H_m(X)=sum_{i=1}^m X^i/i over F_p, G_d=(X^d-1)/(X-1), and assume gcd(G_d,H_m)=1. Write h_j=sum_{i=1}^j 1/i. Define the convergent p-adic number

    K_p(d) = h_d + sum_{j>=1} p^j U(d p^j),
    U(N) = sum_{1<=i<=N, p not dividing i} 1/i.

If K_p(d) is nonzero, put k=v_p(K_p(d)). For a>max(k,0), the discriminant has valuation parity

    v_p(disc(F_n)) = a + max(0,floor(k/2)) (mod 2),

and its normalized unit has residue d Res(G_d,H_m) mod p. If K_p(d)=0, the parity is a+floor(a/2) mod 2 for all a>=1, with the same unit. These are conditional local identities, not a claim of nonvanishing of K_p(d). In particular if v_p(h_d)=2 then k=2, so for every a>=3 the parity is a+1, *not* a.

For an odd square d and even a, k=2 or any k=2,3 mod 4 with k>=2 would certify nonsquareness for all sufficiently large even a, without a unit nonresidue. This remains an uninstantiated square-degree criterion in our bounded search.

## Proof of the new harmonic stabilization

For any p>=5 and integer B>=1, U(pB) is divisible by p^2. Indeed for 0<=b<B, expand (bp+r)^(-1) = r^(-1)-bp r^(-2) modulo p^2. The sum of r^(-2) over 1<=r<p vanishes modulo p by the cyclicity of F_p^*. Pairing r and p-r gives sum r^(-1) = -p sum r^(-2)/2 modulo p^2, hence zero. The underlying total inverse-sum cancellation in odd-prime finite fields is kernel-checked in `Yamamura.Research.HarmonicFiniteField`; the second-order expansion is not. Each complete block contributes zero modulo p^2.

The exact identity h_(pN)=h_N/p+U(pN) gives

    p^a h_(d p^a) = h_d + sum_{j=1}^a p^j U(d p^j).

Terms in the series have valuation >=j+2, hence the tail after a has valuation >=a+3. In particular K_p(d)-h_d has valuation >=3, so h_d of valuation exactly 2 certifies k=2. More generally a finite computation of p^b h_(d p^b) of valuation k<b+3 certifies v_p(K_p(d))=k.

For e=c+a, q=p^e, A=q F_n, the valuation t=v_p(A(1)) equals c+v_p(p^a + p^a h_n). If K is nonzero and a>max(k,0), the tail estimate gives t=c+k. If K=0, the p^a term strictly dominates and t=c+a.

## Cyclotomic parity (independent derivation of the relevant #12 formula)

Factor G_n into G_(p^a) and the monic complementary factor B. Over F_p, B=G_d^(p^a), A=H_m^(p^e). The hypothesis gcd(G_d,H_m)=1 makes Res(B,A) a unit with residue Res(G_d,H_m).

For each j=1,...,a, let z be primitive p^j-th root and pi=z-1. The exact Taylor identity is A(z)-A(1)=p^e sum_{l=1}^n binom(n,l) pi^l/l, from F_n'=G_n. Since v_p(binom(n,l))>=a-v_p(l), the unique minimal valuation term is l=p^j: for b=v_p(l), the lower bound is e+a-2b+p^b/phi(p^j), strictly decreasing up to b=j and increasing thereafter; equality holds at l=p^j because binom(n-1,p^j-1) is a unit. Thus the valuation is e+a-2j+p/(p-1), nonintegral, and there is no cancellation with the rational A(1).

The norm from Q_p(z) contributes phi(p^j) min(t,e+a-2j+p/(p-1)). Its normalized residue is 1: if the constant dominates, its unit is raised to phi(p^j); otherwise the leading term is a rational coefficient times pi^(p^j), with Norm(pi)=p and rational unit again raised to phi(p^j). The remaining factor is 1 modulo pi and has norm 1 modulo p.

The norm contributes odd valuation exactly when t >= e+a-2j+2, since phi(p^j) is even and phi(p^j)*p/(p-1)=p^j is odd. With t=c+k the number of such j is min(a,max(0,floor(k/2))); for a>max(k,0) the outer min is unnecessary. For t=c+a the count is floor(a/2). Finally disc(F_n)=n q^(-(n-1)) Res(G_n,A) for n=1 mod4, so the parity adds a and the normalized unit adds d, as claimed. The published discriminant identity is Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, equations (2),(6). This argument also identifies the precise obstruction to generalizing the 5/7-adic parity rule to every prime.

## Explicit families

For p=43,d=29: h_29 mod 43^3 = 62866 = 34*43^2; gcd(X^29-1,H_29)=X-1 over F_43 (the denominator 1..29 is prime to 43). For all even a>=4, n=29*43^a is 1 mod4 and its discriminant valuation is odd despite v_43(n) even. Thus the published A_n containment implies S_n in these degrees. This is not a claim that these degrees lack other witnesses.

For p=11,d=7: h_7 mod 11^3=1210=10*11^2, gcd(X^7-1,H_7)=X-1. For all odd a>=3, n=7*11^a is 1 mod4 but v_11(disc(F_n)) is even, despite v_11(n) odd. Hence the naive unrestricted parity rule is false. This is a counterexample to an auxiliary claim, not to Yamamura.

## Computation

The companion Python script exhausts the positive harmonic tree for primes 5<=p<=997, through five base-p digits, using exact integer residues. Every positive-valuation h_N must have a positive-valuation parent h_floor(N/p) unless N<p: otherwise the parent divided by p has strictly negative valuation and the other term is integral. For a positive parent j, child jp+r has positive valuation iff h_j/p+sum_(i=1..r)1/i=0 modulo p; full p-block sums vanish. The script computes scaled harmonic sums using finite geometric expansion of inverse units and sums of integer powers, not floating-point arithmetic.

Observed: 166 primes, 2539 positive nodes, 189 with v_p(h_d)>=2, zero p-free odd-square d among those 189. This is a finite digit-depth search only, not a universal nonexistence proof. A larger attempted run through p<=10000 and six digits did not finish and no coverage is claimed. Independent checks of the fast harmonic evaluation against direct modular summation and exact gcds are provided by the replay script.

Lean, lake, elan unavailable; standard tests and verifier NOT RUN. The finite-field inverse cancellation ingredient is now formalized. First remaining formal goal: U(pB)=0 mod p^2 for p>=5, then harmonic recurrence and the nonintegral Taylor minimum from #12. On a Lean-enabled checkout run lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Exact computational replay: python3 Yamamura/Research/deep_harmonic_parity.py. Remaining obstacle: find a square cofactor with deep harmonic valuation and the gcd property, or bypass the harmonic criterion by a degree-dependent witness. No universal theorem, no formal graph link, no route selection.
