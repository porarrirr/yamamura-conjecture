# Exact complementary support certificates for actual cyclotomic norms

Role: mathematical research, target/exploration, #1. Scope comment #7541946720. This is a band-free reduction and exact certificate, not a universal proof.

## Normalization and statement

Let n>1 be odd, L=lcm(1,...,n), G=L F_n, H=(X^n-1)/(X-1), and R_d=Res(Phi_d,G) for 1<d|n. For odd square n, disc(F_n)=n L^(1-n) product R_d (the sign is positive since n=1 mod4). The scalar is a rational square, so the target is exactly nonsquareness of the positive integer product. R_d are odd (G is a nonzero monomial mod 2) and positive if nonzero, by conjugation; the criterion below assumes the product nonzero. These are the actual norms, not Phi_d(2) or auxiliary seeds.

For a nonempty subset S of the nonidentity divisors, put A=product_{d in S} R_d, B=product_{d not in S} Phi_d, C=Res(B,G). Assume A>0 and C!=0. Define
T=product_{p|A, p|C} p^v_p(A), U=A/T.
Then gcd(U,T)=gcd(U,C)=1. For every p|U, v_p(disc(F_n))=v_p(U) modulo 2 at square n. In particular if U is not an integer square, the actual discriminant is nonsquare, with no prime size or band assumption. This is stronger than merely finding an odd valuation in A: it removes the entire support of possible cancellation, not just gcd(A,C) (which can leave shared primes at unequal valuations).

The new useful computation is that T can be determined without computing the integer C or factoring A.

## Complementary modular Euclidean algorithm

For monic B, an integer polynomial G, and modulus M>=1, compute support(B,G,M) as follows:
- M=1: return 1.
- Reduce both polynomials mod M and trim zero leading coefficients.
- While the second polynomial is nonzero, let c be its leading coefficient and g=gcd(c,M). If g=1, do ordinary polynomial Euclidean division mod M and continue with the divisor and remainder. Otherwise 1<g<M; recursively run on the current polynomial pair modulo g and M/g, and multiply the two returned integers. These moduli need not be coprime.
- When the second polynomial vanishes, return M if the first has positive degree, else 1.

Proof: for each prime p|M, throughout unit-leading-coefficient divisions the generated ideal after reduction mod p is unchanged; the divisor degree is preserved and ordinary field division commutes with reduction. Initially B is monic, so both polynomials cannot vanish together over any F_p. This invariant persists in the recursive calls. At a terminal pair (D,0), D has unit leading coefficient if reached by a division (or B was initially monic); thus its degree is unchanged over every F_p. Positive degree is exactly the common-root condition at every prime in that modulus. Since B is monic, p divides Res(B,G) iff their reductions have a common root, even when p|n, p<=n, or the reduction of G loses degree. Induct on modulus at splits and polynomial degree at divisions. The exponents in g and M/g add to v_p(M), including when the factors overlap. Hence the returned integer is exactly product_{p|M,p|C} p^v_p(M). Taking M=A gives T, with no complementary resultant evaluation and no primality test. This works with repeated cyclotomic factors after reduction at ramified primes as well.

## Block classification and remaining obstruction

- n=q^2: S={q} uses only the degree-(q-1) norm; the complement is Phi_(q^2). The same method also tests S={q^2}, but this may be expensive.
- n=q^(2a): S can be a single low layer or a union of low layers. A prime shared among selected layers contributes its actual summed valuation to A; only support in the complement is removed.
- n with several prime factors: arbitrary blocks, including mixed-index factors, are allowed. For 3|n, S={3} gives B=(X^n-1)/(X^3-1) and A=a^2-ab+b^2, where a=c0-c2,b=c1-c2 and c_j sums coefficients of G with exponent j mod3. In the hard third dyadic quarter A=5 mod8 by #96, so it suffices that T !=5 mod8 (T is odd). This explicitly links the factorwise dyadic result to the entire discriminant. No proof of this sufficient condition for all n is known here.

A further exact cut criterion: for each individual divisor e, take the co-singleton block S=all divisors except e (when nonempty). If every such private part U_e is square, then every prime occurring to odd valuation in the total product must divide every R_d. Indeed if p misses R_e, it belongs entirely to the block and survives its complementary support removal. Conversely an odd total valuation at a prime dividing all factors cannot be detected by any proper-block private certificate. Thus co-singleton certificates detect precisely whether a non-universal-support odd valuation exists, while singleton certificates can miss odd valuations shared by several factors. Universal-support primes require another argument. The method does not assert that private primes always exist.

#141/#162/#164/#201 prove or propose independence of auxiliary exponential seed squareclasses. Their exact-order support arguments do not imply any corresponding support statement for G(zeta_d). In fact #62/#73 exhibit odd/odd actual collisions and #181 exhibits square total local units even at a hard degree. #69/#94 study actual prime-power support and #96/#172 mark factorwise dyadic classes. This reduction uses those classes when available but makes no false disjointness assumption. It is independent of admissible-band existence; the missing general statement is that at least one proper block has nonsquare U or that a universal-support odd prime exists.

## Exact replay

Python 3.13.5, SymPy 1.14.0, exact integer arithmetic. 300 seeded synthetic resultant comparisons, four explicit controls (including overlapping split, zero resultant, ramification), and six small harmonic controls passed. Four actual lower-factor certificates (no integer complementary resultant, no factorization of large norm, no prime search):

| n | bits(A) | A mod8 | T | bits(U) | U mod8 |
|---|---:|---:|---:|---:|---:|
|81|232|3|1|232|3|
|225|625|5|9|622|5|
|441|1269|5|1|1269|5|
|729|2095|3|1|2095|3|

Each U was checked nonsquare by exact integer square root. In particular 441=21^2 is in the hard third quarter and every prime of its 3rd cyclotomic norm is private in the actual product. This is an independent direct certificate, not a claim of new finite degree coverage (#96 already covers 441 at p=43). 225 shows a genuinely shared ramified prime removed with its full multiplicity. Local replay: 8.28 s / 131268 KiB. The default command is `python3 Yamamura/Research/check_cyclotomic_private_support.py`.

## Handoff

First mathematical open goal: prove a nonsquare private block universally (already sufficient at d=3 if 3|n and T!=5 mod8), or find an alternative mechanism for universal-support primes and degrees coprime to 3. First formal goal: monic resultant zero mod p iff nonconstant gcd, then Euclidean invariance under coefficient reduction, and the valuation-additivity induction for modulus splitting. Lean/lake unavailable; git ls-remote failed with Could not resolve host: github.com. Lean/cache/repository unit tests/verifier NOT RUN. Next: replay checker, then `lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`. Target, graph, route unchanged. No formal or linked promotion.
