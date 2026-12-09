# Primitive plus-one witnesses in the second leading band

Refs #1 (target, exploration), #2/#92/#151 (second-band bridge), #4/#168 (dyadic formula), #170 (complementary Fermat-factor construction). Primary role: mathematical research. No changes to Target, Result, graph or active route.

## Candidate theorem (elementary proof)

Let n=s^2>1 with s odd and let r>1 be any squarefree divisor of (n+1)/2. Then there exists a prime p=3 mod 8 of exact order ord_p(2)=2r. **Every** such p is a nonsquare-discriminant witness whenever 2 p^e <= n < 3 p^e for an integer e>=1. This includes p|n. More generally, for n=1 mod 4, n=-1 mod 2r and admissible p of this order, the local class of disc(F_n) is [n/2] in Q_p^*/Q_p^{*2}; for n=1 mod 2r it is [n]. These claims require no hypothesis of Artin or GRH.

### Existence and distinctness

Every prime l dividing r is 1 mod 4, since s^2=-1 mod l (and l is odd). In fact the following argument works for every squarefree r>1 with this property, independently of n.

For r odd the cyclotomic identity is
  C_r=Phi_(2r)(2)=prod_(d|r)(2^d+1)^mu(r/d).
Modulo 8 all d>1 factors are 1, while d=1 contributes 3^mu(r)=3, because r is squarefree. Thus C_r is a positive odd integer congruent to 3 mod 8. By the supplementary law for 2 and multiplicativity of the Jacobi symbol, at least one prime factor p has (2/p)=-1 and odd multiplicity.

Every prime dividing C_r has order of 2 dividing 2r because Phi_(2r)(X) divides X^(2r)-1 over Z. A prime p=5 mod 8 would have v2(ord_p(2))=2 by Euler's criterion and v2(p-1)=2, impossible for odd r. Thus an odd-valuation factor with (2/p)=-1 has p=3 mod 8. Such a prime cannot divide 2r (all prime factors of r are 1 mod 4). Hence X^(2r)-1 is separable modulo p; its cyclotomic factors are pairwise coprime, so the root 2 of Phi_(2r) has exact order 2r. In particular p>3. This proves existence, and different r give disjoint sets of selected primes. None can be the Fermat-order primes of #170.

Consequently, if k=omega((n+1)/2), at least 2^k-1 distinct prime candidates are constructible (one per nontrivial squarefree divisor); no band admissibility is asserted by this count.

### Independent local bridge, including ramification

Write q=p^e, G_n=(X^n-1)/(X-1), and A=q F_n. Under 2q<=n<3q, with p>3, A has p-integral coefficients; only k=q and k=2q survive reduction, giving Abar=X^q+(1/2)X^(2q)=(X(X+2)/2)^q. For odd n, G_n has even degree, constant coefficient 1, and Res(G_n,X)=1. The standard multiplicativity and evaluation rules for a monic resultant give
  Res(G_n,A) mod p = 2^(-(n-1)) (2^n+1)/3.
Here the q-th power acts trivially on F_p, including when G_n has repeated roots. This can alternatively be proved with the multiplication determinant, without root separability.

For n=1 mod 4, the derivative F'_n=G_n and leading coefficient 1/n give
  q^(n-1) disc(F_n) = n Res(G_n,A).
The prefactor q^(n-1) is a rational square. If n=-1 mod 2r then 2^n=1/2 mod p, so the resultant is a unit with squareclass [1/2]; if n=1 mod 2r its squareclass is [1]. Unit classes in Q_p follow by Hensel. The factor n is retained exactly, even when p|n; in the square-degree case it disappears. Since (2/p)=-1 the former class is nonsquare.

## Infinite families and simultaneous witnesses

Fix squarefree R>1 supported on primes 1 mod 4. Choose a selected p_r for every r>1 dividing R as above. Let the list have J=2^omega(R)-1 distinct primes. There are arbitrarily large positive integers t such that, simultaneously for all i,
  |t log(p_1)/log(p_i) - e_i| < epsilon/log(p_i)
for some positive integers e_i, with e_1=t. This is homogeneous simultaneous Dirichlet approximation (or compact-torus recurrence); if a bounded recurrence denominator is exact, its multiples work. Take epsilon>0 small enough that 2 < (5/2) exp(+-epsilon) < 3. Choose a fixed odd residue class s mod 2R with s^2=-1 mod R, possible by CRT and the supplementary law for -1. Select s in that class nearest sqrt((5/2) p_1^t); the relative error in s^2 tends to zero. For large t each p_i^e_i is within exp(+-epsilon) of p_1^t, so all J second-band witnesses apply simultaneously. This constructs infinitely many square degrees having J explicitly specified distinct local witnesses. CRT can additionally force v2(s^2-1)=a for any fixed a>=3, by s=1+2^(a-1) mod 2^a; use modulus 2^a R instead.

For an individual fixed selected prime p, infinitely many of its witnesses lie in the hard dyadic quarter: irrationality of log(p)/log(2) makes the fractional parts of log_2((5/2)p^e) dense, so choose an infinite subsequence in a compact subinterval of (log_2(3/2),log_2(7/4)). The same bounded-error CRT rounding preserves that phase and the band. This does not assert simultaneous hard-quarter witnesses for every prescribed list of primes.

## Exact checks and explicit limitation

Replay: python3 Yamamura/Research/check_plus_one_cyclotomic_band.py
Equivalent standalone Python 3.13.5 / SymPy 1.14.0 run passed, 25.93 s, 131696 KiB peak RSS:
- 27 cyclotomic values for squarefree r<=221, nine complete small factorizations.
- All 1223 eligible p<=200000 (p=3 mod 8, ord_p(2)=2r for squarefree r supported on primes 1 mod 4); all odd roots s<=100000 and every admissible positive exponent for these primes. 7859 witness triples, 7338 distinct roots, 1532 hard-quarter roots. This is scope-limited, not exhaustive over unbounded p.
- 27 independently computed modular resultants by direct coefficient reduction, including three p|n controls and both +/- residue classes.
- Example s=86429, p=60659, r=30329, e=2 in hard dyadic quarter. Four simultaneous witnesses for s=66347: (p,r,e)=(1259,629,3),(39443,19721,2),(41411,20705,2),(43691,17,2).

**Obstruction to pointwise completion by this route:** If (n+1)/2 is prime, its only nontrivial squarefree divisor r is (n+1)/2, so an exact-order prime is at least 2r+1=n+2, never admissible. Explicit hard-quarter degrees n=25 and n=841 exhibit this obstruction. They are not counterexamples to Yamamura; they have other witnesses. No infinitude assertion for prime values of (s^2+1)/2. Even for composite (n+1)/2 there is no uniform guarantee that a chosen cyclotomic factor belongs to a necessary prime-power band.

Lean/lake/elan unavailable in the local environment. Cache, repository tests and verifier NOT RUN; draft candidate only. First unresolved formal goal: squarefree cyclotomic evaluation modulo 8, Jacobi supplement, and exact order via separability; then the second-band bridge (#92/#151). Next commands: lake exe cache get; python3 Yamamura/Research/check_plus_one_cyclotomic_band.py; python3 -m unittest discover -s tests; python3 scripts/verify.py. Do not promote graph or claim the full conjecture. The central pointwise witness obligation remains.
