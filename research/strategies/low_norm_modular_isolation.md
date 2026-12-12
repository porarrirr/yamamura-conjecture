# Low-order actual norm certificates by modular complementary resultants

Role: mathematical research; #1, graph node target, exploration. Scope comment #issuecomment-7541958628. Related #24/#62/#69/#70/#73/#81/#96/#141/#162/#164/#201/#227. This is an exact, band-free sufficient criterion and executable certificate, not an assertion of universal private primes. In particular the auxiliary seed squareclasses in #141/#162/#164 are not actual harmonic norm squareclasses; #201 still requires an admissible band. No change to target, graph or route.

## Algebraic reduction

For odd n>1 put L=lcm(1,...,n), G=L F_n, Q=(X^n-1)/(X-1), R_d=Res(Phi_d,G) for 1<d|n. G mod 2 is a monomial (the unique maximal 2-adic denominator), so every R_d is odd and nonzero; complex conjugate pairing gives positivity. Since F'_n=Q and lc(F_n)=1/n, for n=s^2 odd the signed discriminant formula is D_n=n L^(1-n) P_n, P_n=prod R_d, and the prefactor is a rational square. Thus D_n is nonsquare iff P_n is nonsquare. No prime-band assumption.

**Certificate lemma (arbitrary nonempty subset of the divisors).** Let S be a subset of {d>1:d|n}, A=prod_(d in S) Phi_d, C=Q/A, N=Res(A,G)>0. Suppose an integer M>1 is nonsquare, divides N, gcd(M,N/M)=1, and there exist U,V in (Z/MZ)[X] with U G+V C=1. Then P_n and D_n are nonsquares. In fact an odd-valuation prime p of M is a witness with v_p(D_n) odd. Proof: select p with v_p(M) odd, guaranteed by unique factorization. The gcd hypothesis gives v_p(N)=v_p(M). Reduce Bezout identity mod p. Monic C and G have no common root over the algebraic closure of F_p, hence Res(C,G) is a unit modulo p (including p|n and p|L; no separability needed). Thus v_p(P_n)=v_p(M) odd. The rational square prefactor contributes an even valuation. Q=A C gives exact resultant factorization. This argument also works when M contains primes <=n; stripping L merely gives the optional stronger p>n.

Equivalent private-support condition: gcd(M,Res(C,G))=1. Indeed reduction modulo every prime dividing M gives coprimality in the finite field, equivalent to invertibility of multiplication by G on the free (Z/MZ)-module (Z/MZ)[X]/C, by determinant. An inverse gives Bezout. This proof does not assume that the coefficient ring is a field. In the degenerate C=1 case the Bezout condition is automatic.

For an explicit certificate without factoring N, compute N by reducing G mod the small monic A and taking the resulting low-degree resultant. Let M=N. Optionally repeatedly divide M by gcd(M,L) until gcd(M,L)=1. Whenever Euclid over Z/MZ encounters nonzero leading coefficient c that is not a unit, remove the *entire* prime support of gcd(c,M) by repeated gcd division and restart. All surviving M satisfy gcd(M,N/M)=1. A unit constant at the end proves a Bezout identity using only unit divisions. If M is nonsquare at this point the lemma applies. A nonunit pivot need not be a genuine collision; this conservative procedure can discard private primes. A zero final remainder with a positive-degree unit-leading gcd shows common roots modulo all primes of that surviving M. Neither failure proves D_n square. The method never treats a nonunit pivot as invertible.

This uses one small norm rather than the full norm or factorization, and permits blocks rather than requiring pairwise squareclass independence. It isolates from *all* complementary divisors at once, including when their norms are not computed. Related exact full-norm gcd tests #70/#81 compute large norms; the present modular certificate instead uses only a low norm and a polynomial inverse. For a single chosen order d, deg A=phi(d), e.g. d=3 is degree 2 regardless of n. The degree of C still grows with n; this is not a uniform complexity claim.

## Degree classification and first global obligations

For n=q^(2a), q odd prime, select d=q, rather than presuppose maximal order n has a private prime. For n with multiple prime divisors one can select a small divisor or block, and the same C test covers all mixed orders. If 3|n and b=6, #96 gives R_3=5 mod8; a direct formula is R_3=B0^2-B0 B1+B1^2 where T_i=sum of coefficients of G with exponent congruent to i mod 3, B0=T0-T2, B1=T1-T2. Hence before stripping, R_3 is always nonsquare in that class, independently of the size of n. If gcd(R_3,L)=1 and the complementary Bezout identity holds mod R_3, the entire discriminant is certified by the lemma. More generally it suffices to retain any nonsquare saturated divisor. For 3 not dividing n, #96 gives no factorwise dyadic obstruction in the hard quarter, so the actual low norm must be shown nonsquare separately. For prime squares q^2 the complement to Phi_q is simply Phi_(q^2); for arbitrary prime powers and mixed n the complement remains a single monic polynomial.

Uniform pairwise isolation is false (#62/#73). In particular #73 gives n=7^6 and p=1411789, with odd valuations in both R_n and R_(7^5). It refutes the blanket prime-power isolation statement, not the existence of a private prime for every degree. An odd valuation in the maximal norm alone cannot justify the discriminant conclusion. Conversely a private odd prime in *any* block suffices. The remaining pointwise problem is proving existence of a nonsquare saturated divisor with a complementary inverse, or using unit nonresidues when every such certificate fails. The lemma is sufficient, not necessary, and does not establish the sought all-degree existence theorem.

## Exact local replay

Python 3.13.5 / SymPy 1.14.0, standalone equivalent routines. No primality or factorization of the large modulus was used for the three private-support cases.

| n | d | N/M | bitlength M | M mod 8 | Euclid steps |
|---|---|---|---|---|---|
|25|5|11|134|3|20|
|49|7|1|427|1|42|
|441|3|103|1263|3|438|

Each M was strictly between consecutive integer squares and coprime to N/M; Euclid reached a unit constant without nonunit pivot. Note n=49 demonstrates that the method does not require a dyadic obstruction in the factor itself. These are independent certificates, not claims of new degree coverage.

Additionally n=841, d=29, p=9281 (prime): exact R_29 mod p^2 = 30970697, nonzero and divisible by p. Complement Euclid mod p reached a unit constant in 812 steps. Thus this prime from the actual low-order norm gives an odd valuation of the discriminant, not a band character. For n=3249 and 6561, exact R_3 has 9290 and 18908 bits respectively, equals 5 mod8 and is coprime to L; this alone is NOT a discriminant certificate. A full-modulus GMP C++ Euclid attempt on 3249 timed out under a 45s combined command limit (441 control completed in 0.15s). See failures/low_norm_modular_euclid_limit.md. No claim on the 3249/6561 complementary gcd.

Replay: python3 Yamamura/Research/check_low_norm_modular_isolation.py
Optional full-modulus attempt: python3 Yamamura/Research/check_low_norm_modular_isolation.py 3249,3 (potentially expensive; not completed locally).

Lean/lake/elan unavailable; git ls-remote failed with DNS resolution. Lean, cache, repository tests, and verifier NOT RUN. The committed checker consolidates equivalent local tested routines, not separately executed from a repository checkout. First formal obligation: unit-leading Euclidean division gives a Bezout identity over ZMod M, then reduction to ZMod p, resultant unit criterion, saturated divisor valuation parity. Next run checker and lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Candidate status only, no graph promotions.