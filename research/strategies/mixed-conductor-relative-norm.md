# Mixed-conductor relative norm recursion and an exact rank-eight certificate

Refs #1 (target / exploration), #69/#73/#94/#96/#141/#162/#164/#201/#227, concurrent #231/#234/#235.
Primary role: mathematical research. Scope comment: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541984093.
The scope was narrowed after finding concurrent #234/#235: those cover auxiliary-support separation and complementary modular gcd. Here the new delta is a mixed-conductor relative norm recurrence, valid also modulo arbitrary composite moduli, and a complete actual-norm squareclass rank certificate at n=441. The packed convolution comes from #94; the new recursion covers adjoining a new prime as well as increasing its exponent. No degree coverage beyond prior broad finite searches is claimed.

## Exact statement and discriminant bridge

Let n=s², s odd >1, L=lcm(1,...,n), G=L F_n, F_n=1+sum_{k=1}^n X^k/k. For each d>1 dividing n let R_d=Res(Phi_d,G)=N_{Q(zeta_d)/Q}(G(zeta_d)).
All R_d are positive (complex conjugate pairing) and odd (G mod 2 is a monomial). From F_n'=1+X+...+X^(n-1), the leading coefficient 1/n, and n=1 mod 4,

    disc(F_n) = n L^(1-n) product_{d|n,d>1} R_d.

The scalar is a rational square. Thus a nonzero parity row of the **actual** norms, or a nonsquare unit of their full product, is a witness without any restriction on p or its band. This is not an inference from the auxiliary value (2^n+1)/3.

## Integral relative norm recurrence, all odd conductors

Fix odd d>1, a prime q|d, m=d/q, and write A(X) as a length-d coefficient vector modulo X^d-1. Put Y=zeta_d^q, a primitive mth root. Work initially over C_m=Z[Y]/(Y^m-1), where Y is a formal unit.

If q|m, use the free rank-q algebra C_m[X]/(X^q-Y). At the cyclotomic specialization this is the relative extension Q(zeta_d)/Q(zeta_m) of degree q, since phi(d)/phi(m)=q. The trace of X^j for 0<=j<d is zero when q does not divide j, and q Y^(j/q) otherwise. Indeed multiplication by X^j permutes the q basis residues modulo q and has diagonal entries only when q|j.

If q does not divide m, choose u with qu=1 mod m (u=0 when m=1), and use C_m[B]/Phi_q(B), with X=Y^u B. The element X satisfies X^d=1. At specialization the q-1 conjugates over Q(zeta_m) are Y^u B for all primitive qth roots B. This follows from the CRT for the exponents modulo d. Therefore the trace of X^j is Y^(uj) times (q-1 if q|j, otherwise -1). The formula holds in C_m itself by the prime cyclotomic trace identity (or the trace of the companion matrix of Phi_q). This algebra is free of rank q-1.

In either case, r=rank, let T_k be the trace of multiplication by A^k, computed by cyclic convolution in length d followed by the corresponding trace map. Newton's identities for the characteristic polynomial of multiplication by A give E_0=1 and

    k E_k = sum_{j=1}^k (-1)^(j-1) E_(k-j) T_j,  1<=k<=r.

Every E_k belongs to C_m: it is a signed characteristic coefficient of the integral multiplication matrix. The ring C_m is free over Z, so the displayed division by k is coefficientwise exact. E_r is the determinant of multiplication, hence the relative norm after specialization. Recurse on the length-m coefficient vector E_r. At d=1 return the sole coefficient. Norm transitivity proves exact equality with Res(Phi_d,A) for every integer polynomial (including zeros) and every odd d. No simple-root or unramified-prime hypothesis occurs. The arithmetic recurrence terminates as m<d. Cyclic convolution is ordinary polynomial multiplication reduced modulo X^d-1; signed packing is only an implementation optimization.

### Arbitrary composite modulus

For desired M>=2, at this level compute power traces modulo B_0=M*r!. After step k-1 the stored E_i for i<=k-1 are valid modulo B_(k-1)=M*r!/(k-1)! (each was stored at a multiple of this modulus). The right hand side can therefore be computed modulo B_(k-1). Its coefficient residues are divisible by k because the exact right side is k E_k and B_(k-1) is divisible by k. Divide integer representatives by k and reduce to B_k=B_(k-1)/k. At k=r this yields E_r modulo M. Recursively evaluating the next level modulo M is legitimate because each determinant is a polynomial with integral coefficients in its input coefficients. This gives the same true norm modulo M, even when M shares primes with d or r!. In particular arbitrary p-adic depths and nonunit pivots are permitted; no division by a nonunit modulo M is performed. This is an exact modular algorithm, not a claim of a uniform modulus sufficient to find a witness.

## A full actual squareclass rank certificate, n=441=21²

Here floor(log2 n)=8 and floor(n/2^6)=6. Let S_d be R_d with all prime factors <=n removed by repeated gcd with L. This retains exactly all valuations at primes >n. If the S_d are pairwise coprime and each nonsquare, then for every d there is a prime p_d>n of odd valuation in R_d and zero valuation in every other R_e. Indeed a positive nonsquare integer has an odd prime valuation; coprimality supplies privacy. Thus **all eight actual classes** [R_d] are linearly independent over F2. In particular their all-one sum is nonzero, proving the true discriminant nonsquare without factoring the huge norms or imposing any prime-search cutoff.

Exact length / stripped length in bits, ascending d:

| d | R_d bits | S_d bits |
|---|---:|---:|
|3|1269|1263|
|7|3809|3809|
|9|3810|3810|
|21|7621|7616|
|49|26669|26669|
|63|22861|22854|
|147|53340|53340|
|441|160018|160018|

All 8 integer-square tests are negative; all 28 distinct pairwise gcds of S_d are 1. This is stronger than one private low factor at n=441 (#235), and extends the prime-power rank computations (#94) to a mixed conductor. In particular it gives private odd-valuation primes for the maximum index 441 itself, without searching for those primes. At n=25,49 the same algorithm also recovers two private nonsquares each (controls, not new degree claims).

## Independent modular control outside every leading band

At n=3249=57², b=6, p=3251>n, all actual norm residues modulo p² in order d=3,9,19,57,171,361,1083,3249 are:

    5557421, 2236290, 2652410, 2015997, 3202883, 3629272, 8076090, 725902.

Product modulo p² is 1745558, product modulo p is 3022; Euler criterion is 3250=-1 mod p. Independent GF(p) polynomial resultants give 1462,2853,2845,377,648,1156,606,929 respectively. Since p>n, p does not divide L, and the square scalar n L^(1-n) does not affect the character. Hence disc(F_3249) is nonsquare in Q_p. The prime is above the degree, not in a harmonic leading band. No novelty of finite degree coverage claimed.

## Obstruction and remaining goal

#141/#162/#164/#201 establish candidate squareclass or primitive-order results for auxiliary seeds, not R_d. Concurrent #234 already gives the exact n=441,p=3529 maximal auxiliary order counterexample; independent calculation here also found this before reading #234, so it is credited there, not presented as new. At that prime all actual norms are local squares according to #234, and our direct Horner evaluations agree with the actual norm residues. #73 shows split-prime primitive/lower cancellation in n=7^6 (outside b=6). #96 gives a necessary mod-8 collision graph. None of these rules out cancellation generally.

For every hard square n, the recurrence is valid, but the assertion that at least one S_d is nonsquare and private, or more generally that the all-one vector is outside the actual squareclass relation kernel (#234), is still unproved. Pairwise gcds being 1 in n=441 do not establish this universally; #73 refutes general disjoint support. The exact recurrence enables norm comparison without a band constraint; it is not itself a non-square estimate. For n=q^(2a), the recurrence consists of repeated-prime layers and a final prime step; for mixed n each first occurrence of a prime uses the q-1 trace formula. The remaining proof obligation is uniform nonzero actual norm parity (or full-product unit character), with cancellation allowed. No full conjecture proof/refutation.

## Reproduction and handoff

Python 3.13.5 / SymPy 1.14.0. Locally ran the equivalent exact and modular component implementations, with 39 independent exact random resultants (13 odd conductors, 3 polynomials each), 312 modular random comparisons (separate seed), 48 modular checks of the eight exact n=441 factors, and 16 independent split-prime layer comparisons by direct Horner. Exact n=441 rank audit completed in 0.903 s after controls; exact control run 2.78 s / 133328 KiB. Modular/actual controls run 3.23 s / 133580 KiB. Eight independent GF(3251) resultants at n=3249 passed (18.457 s cumulative). The combined submitted source transcribes those components and uses a single random seed for both checks; the combined repository checkout replay is NOT RUN. An exploratory exact n=1225 run reached d=245 before a 20 s command timeout, not a completed certificate (n=1225 is outside hard quarter). A preliminary separate split-prime collision scan, not part of the proof, found no primitive/lower collision among 981 split pairs in 60 hard squares n<=300000, p<=min(200n,30000000); an initial indexing bug was fixed before that run; a larger scan timed out. No coverage claim from that exploratory scan and no negative global inference.

Lean 4.36.0, lake, cache, repository unit tests, verifier NOT RUN (lean/lake unavailable on PATH, no full checkout). Draft PR, candidate prose proof. The reciprocal Chebyshev trace expansion and compressed geometric trace-sum evaluation are kernel-checked in `Yamamura.Research.TraceCyclotomic`. First remaining formal obligation: prove the stated monomial trace formulas in the free rank-q or rank-(q-1) algebra; then characteristic coefficient Newton identities and specialization of determinant/norm; then modular exact-division lemma. Next commands:

    python3 Yamamura/Research/mixed_cyclotomic_norm.py --independent
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Target, Result, graph and route untouched; no formal/linked promotion.
