# Complete two more prime-cofactor families: 11q and 13q

Role: mathematical research; target / exploration (#1). Related #90 (9q), #2 (leading bands). No graph or selected-route change. Lean verification: normalized valuation parity is now kernel-checked; the resultant reduction itself is not formalized.

## Claim

For every prime q and m in {11,13}, the discriminant of F_(mq) is not a rational square. Consequently the published alternating-group containment gives Gal(F_(mq)/Q) = S_(mq). The claim is a mathematical candidate pending independent review/formalization. It is not the full conjecture.

A more general reduction: for any fixed odd m and odd a>0, q>m prime, n=m q^a congruent to 1 mod 4, it suffices that q does not divide R_m Y_m, defined below. Thus the same explicit exceptional primes work for arbitrary odd exponents a, but the exceptional powers with a>1 are NOT discharged by the finite certificate.

## Reduction

Let G_n=1+x+...+x^(n-1), L_m=lcm(1,...,m), and
H_m=L_m/m + sum_(j=1)^(m-1) (L_m/j)x^j.
Write R_m=Res(G_m,H_m), Y_m=H_m(1).
The known discriminant formula is
D_n=(-1)^(n(n-1)/2) n Res(G_n,F_n).
See Cullinan–Gajek-Leonard, INTEGERS 25 (2025) A39, eq. (2), Prop. 1 and Thm. 5 (https://math.colgate.edu/~integers/z39/z39.pdf).

If q>m and n=m q^a, normalize by q^a. All coefficients of q^a F_n are q-integral, and its reduction is (1/L_m) H_m(x^(q^a)) modulo x^n-1, because only exponents divisible by q^a survive and the term j=m becomes constant. In characteristic q, G_n=(x-1)^(q^a-1) G_m^(q^a). The map t -> t^(q^a) permutes the m-th roots (q coprime to m); H_m has coefficients in F_q. Hence the normalized resultant reduces to L_m^(-(n-1)) R_m^(q^a) Y_m^(q^a-1). If q does not divide R_m Y_m, the resultant is a q-unit and v_q(D_n)=a-a(n-1), odd when a odd and n odd. This includes the published a=1 reduction and does not require construction of the degree-n polynomial.

For mq not congruent to 1 mod 4, the cited Proposition 1 applies (q=2 included). For mq congruent to 1 mod 4 and q prime, it remains to treat q<=m or q dividing R_m Y_m.

## Exact factorization

For multiplication by H_m on Z[x]/(x^m-1), the circulant matrix has entries h_(i-j mod m). Its determinant equals Y_m R_m, by the root product over all m-th roots of unity. Bareiss exact elimination on this matrix is implemented independently of the rational discriminant and of any CAS.

m=11: L=27720,
R=683 * 152204631679 * 442897882861745106867905569451,
Y=97 * 863.

m=13: L=360360,
R=120602994207489750269 * 6365982112156308702055978897082463626751332069,
Y=29 * 43 * 919.

All factors are prime by the supplied recursive Lucas certificates (trial division for leaves below 10^6). For a claimed prime N, the checker verifies the full factorization of N-1 into certified primes, a^(N-1)=1 mod N and gcd(a^((N-1)/r)-1,N)=1 for each prime r|N-1. Indeed any prime divisor ell of N then has ord_ell(a)=N-1, so ell>=N. No probable-prime premise is used. This proves the exceptional lists are complete.

## Auxiliary local witnesses

Let n odd, n=1 mod 4, p odd prime not dividing n, P=p^e<=n<pP. Put b=floor(n/P). The integral normalization p^e F_n reduces to sum_(j=1)^b x^(jP)/j. The P-th power map permutes the nontrivial n-th roots in characteristic p. Since n-1 is even, the discriminant square class is that of n times the normalized resultant. In band b=1 the product over the nontrivial roots is 1, hence nonsquare n mod p certifies the claim. In band b=2, p>3, factor out x and take the product of 1+x/2 over the nontrivial n-th roots. It equals (2^n+1)/(3*2^(n-1)), since n is odd. Its denominator 2^(n-1) is a square, so a nonzero nonsquare n(2^n+1)/3 mod p suffices. Zero is never accepted as a witness.

Each row below is (q,p,e,b,unit mod p), with n=mq:

| m | q | p | e | b | unit |
|---|---:|---:|---:|---:|---:|
|11|3|5|2|1|3|
|11|7|43|1|1|34|
|11|11|43|1|2|8|
|11|683|19|3|1|8|
|11|863|17|3|1|7|
|11|152204631679|3|25|1|2|
|11|442897882861745106867905569451|41|19|1|7|
|13|5|41|1|1|24|
|13|13|61|1|2|44|
|13|29|3|5|1|2|
|13|120602994207489750269|3|44|1|2|
|13|6365982112156308702055978897082463626751332069|3|98|1|2|

The checker establishes p prime, p not dividing n, P<=n<pP, floor(n/P)=b, and Euler's criterion unit^((p-1)/2)=-1 mod p for every row. All 12 rows pass; the largest degree is >10^46, but no degree-sized allocation is needed. This completes the two families at a=1, subject only to the known discriminant reduction, not an empirical bound. Prime powers at exceptional q with odd a>1 remain open under this route.

## Verification and handoff

Run `python3 Yamamura/Research/check_eleven_thirteen_times_prime.py` (standard library, Python >=3.9, exact integers, no factorization library needed). An independent SymPy resultant computation agrees with the exact R values; ECM was used for discovery only. The exact standalone replay passed in the local Python environment. Standard Lean and repository harness were not run (Lean/lake unavailable). The oddness of the displayed normalized valuation is kernel-checked in `Yamamura.Research.PrimeCofactorValuation`. First unresolved formal goal: for q>m, n=m q^a, the reduction of the normalized resultant is the displayed R_m/Y_m product; then formalize the two band lemmas and Lucas certificates. Next commands: `lake exe cache get`; `python3 -m unittest discover -s tests`; `python3 scripts/verify.py`. The proof graph remains at candidate/exploration. The pointwise all-degree nonsquare obligation, especially arbitrary odd squares and unbounded cofactors, is not resolved.