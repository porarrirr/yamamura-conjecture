# Complete prime families with multipliers 11, 13 and 15

Role: mathematical research; target node, exploration; refs #1, #2, #54, #90. Candidate pending Lean and review. No route or graph edits.

## Exact claim

For every prime q and m in {11,13,15}, the discriminant of F_(mq) is not a rational square. Consequently the published irreducibility and alternating-group containment imply the Yamamura conjecture in these three infinite families. This complements #90 (m=9) but does not solve arbitrary degrees.

We rely on the already published non-1-mod-4 cases (Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, Proposition 1) and the discriminant formula (2). We independently prove the sufficient reduction for the remaining cases, rather than relying on the inconsistent intersection/union wording of the exceptional set in Section 4. No other unpublished mathematical assumption.

## Reduction to finitely many prime divisors

Write G_n=1+x+...+x^(n-1), H_b=sum_{k=1}^b x^k/k, and X(m)=Res(G_m,H_m), Y(m)=H_m(1). If n=mq, q>m and n=1 mod 4, qF_n is q-integral with reduction H_m(x^q)=H_m(x)^q. Also G_n mod q = (x-1)^(q-1) G_m^q. Thus

    Res(G_n,qF_n) mod q = X(m)^(q^2) Y(m)^(q(q-1)).

(The equivalent expression X(m)^q Y(m)^(q-1) holds in F_q.) If q divides neither numerator, this resultant is a q-adic unit. The exact identity D_n = n Res(G_n,F_n) for n=1 mod 4 gives v_q(D_n)=1-(n-1)=2-n, which is odd. So it suffices to test primes q<=m and all prime divisors of either numerator that satisfy mq=1 mod 4. All other degrees are covered by Proposition 1.

## Certificate for each exceptional degree without constructing F_n

For any odd prime p<=n, p not dividing n, n=1 mod 4, let e=floor(log_p n) (computed by integer multiplication), b=floor(n/p^e)<p. The p-integral polynomial A=p^e F_n reduces to H_b(x^(p^e)). The n-th roots of unity over the algebraic closure of F_p are distinct and raising to p^e permutes the nonidentity roots. Hence

    Res(G_n,A) = Res(G_n,H_b) mod p.

Because n-1 is even, p^(e(n-1)) D_n differs from D_n by a rational square factor and reduces to u=n Res(G_n,H_b) mod p. A nonzero quadratic nonresidue u proves D_n is not a rational square: an integral rational square with nonzero residue must reduce to a square.

Compute r=Res(G_n,H_b) in degree b (not n): let c=1/b and B=H_b/c monic over F_p. By the product formula, since (n-1)b is even,

    r = c^(n-1) det(M_{G_n mod B} : F_p[x]/B -> F_p[x]/B).

For any monic B the determinant formula includes multiplicities and does not require B separable. Compute G_n modulo B via the monoid (a,s)*(b,t)=(ab,s+at), starting from (x,1), using binary exponentiation to exponent n. This requires O(log n) ring multiplications, with ring degree b<p. The determinant is computed using exact modular Gaussian elimination. Thus the witness at p=3 for the 47-digit degree 82757767458032013126727725662072027147767316897 needs only b=1. No approximate arithmetic or full-degree polynomial used.

## Exact finite exhaustion

In the following table, numerator means positive numerator after reduction to lowest terms. All factors are prime, as certified by the replay (107 primes total including 83 recursively checked Lucas certificates; other primes by trial division).

| m | numerator X(m), factored | numerator Y(m), factored |
|---|---|---|
| 11 | 683 * 152204631679 * 442897882861745106867905569451 | 97 * 863 |
| 13 | 120602994207489750269 * 6365982112156308702055978897082463626751332069 | 29 * 43 * 919 |
| 15 | 19 * 31 * 61^2 * 241 * 81701 * 58507483 * 5384925781 * 2545023458820071 * 2720190787416872436200766005701 | 29 * 41233 |

For independent verification of the numerators: let L=lcm(1,...,m). Compute the exact integer determinant of multiplication by L H_m in Z[x]/G_m using fraction-free Bareiss elimination; divide by gcd with L^(m-1) to obtain numerator X. Compute numerator Y directly as a reduced sum. The replay verifies the complete factorizations, not just divisibility. For each purported prime P>100 it checks a complete recursively certified factorization of P-1, Fermat congruence a^(P-1)=1 mod P and gcd(a^((P-1)/r)-1,P)=1 for every prime r|P-1. For any prime divisor of P, the order of a must therefore be P-1, forcing that divisor to be P itself. This is a deterministic primality certificate, not a probable-prime test.

All remaining (m,q) are listed below. The p, b, r, u columns are recomputed from scratch by the replay; each u is nonzero and satisfies Euler's criterion for a nonsquare.

| m | q | p | b | r | u |
|---:|---:|---:|---:|---:|---:|
|11|3|5|1|1|3|
|11|7|5|3|1|2|
|11|11|13|9|7|2|
|11|683|5|2|1|3|
|11|863|5|3|1|3|
|11|152204631679|3|1|1|2|
|11|442897882861745106867905569451|23|5|1|22|
|13|5|19|3|1|8|
|13|13|7|3|3|3|
|13|29|3|1|1|2|
|13|120602994207489750269|3|1|1|2|
|13|6365982112156308702055978897082463626751332069|3|1|1|2|
|15|3|23|1|1|22|
|15|7|23|4|17|14|
|15|11|7|3|6|3|
|15|19|23|12|11|7|
|15|31|7|1|1|3|
|15|58507483|23|5|14|19|
|15|2545023458820071|7|3|2|3|

No exceptions remain in these families. The script derives the exception set from the factorization and checks that there is exactly one supplied witness for each eligible q, rejecting missing or unused witnesses. It also cross-checks eight small n<=169 cases against independently constructed full normalized polynomials and full-degree determinants. Exploration used Python/SymPy to obtain the factors and separate resultant witness values; the committed self-contained replay was executed exactly in hosted V8 with 19 successful cases, 107 certified primes and eight independent full-degree checks. Standalone Node replay, Lean and standard repository harness not run.

## Limits and next goal

This removes the finite-exception obstacle for three additional fixed multipliers, but does not imply uniform control of m or all composite n. In particular it does not establish existence of an auxiliary prime for every prescribed odd square. The algorithm certifies a proposed prime in time polynomial in b and log n, not existence of such a prime.

First formal goal: the p-integral coefficient reduction of p^e F_n to H_b(X^(p^e)), then the permutation of nonidentity roots under Frobenius and the monic quotient determinant identity. Link with #54's discriminant formula. Next commands:

    node Yamamura/Research/check_fixed_prime_families_11_13_15.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Lean executable available in this session; candidate mathematical proof, not a formal declaration. Literature: https://math.colgate.edu/~integers/z39/z39.pdf .
