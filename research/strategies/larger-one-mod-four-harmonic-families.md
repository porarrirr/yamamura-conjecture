# Forty-five additional even-order harmonic families

Mathematical research; target/exploration #1, building on #144, #145 and #113/#121, #125, #117. Candidate, not Lean-verified. No graph, target or route changes.

## Exact claim

Let p be any of the following 45 primes (all 1 mod 4):
229,233,269,313,401,409,421,449,457,461,509,521,541,557,569,577,593,601,613,617,641,653,673,677,701,709,733,757,761,769,773,797,809,821,829,853,857,877,881,929,937,941,953,977,997.

For every positive odd a, every positive odd p-free m with m=1 mod 4, and n=m p^a, suppose ord_r(p) is even for every prime r|m. Then v_p(disc F_n) is odd. In particular the published alternating containment implies Gal(F_n)=S_n. These are unbounded m and a statements, not bounded degree scans.

For p=433 the same claim holds for a=1 and for every odd a>=3 unless m equals the single explicit exception
M=17791676830924374721630771744271352293524027372510757550456420852609526321.
In particular the exception cannot affect m=q^b for prime q and positive b, since M is divisible by distinct primes 15401 and 46414793. No conclusion for the excluded pair (433,M) from this method.

For p=229,233,269,313 the even-order assumption can additionally be dropped if the leading base-p digit b=floor(m/p^h), h=floor(log_p m), belongs to the corresponding BANDS table in the checker. Exactly 156 such pairs (p,b), all with 1<=b<=64, are certified by finite-field factorization. The only p=233 exceptional node has b=232, outside the bands. No claim for unlisted bands; their failure of the sufficient test is not a counterexample.

The complementary odd n=3 mod 4 are covered by the published negative discriminant case. The result does not prove the conjecture for arbitrary nonsquare degrees or odd squares, and does not assert the new families are disjoint from other witnesses.

## Local parity argument

Use Cullinan–Gajek-Leonard, INTEGERS 25 (2025) A39, eq. (2) and the alternating containment cited there (https://math.colgate.edu/~integers/z39/z39.pdf). Let G_n=(X^n-1)/(X-1), A=p^(a+h)F_n. Their discriminant formula gives
    v_p(disc F_n) = a -(n-1)(a+h) + v_p(Res(G_n,A)).
The middle term is even. Each n-th root of unity uniquely equals eta xi, eta^m=1, xi^(p^a)=1. For eta!=1 the full wild-fiber product of A(eta xi) belongs to the unramified field Q_p(mu_m): it is a resultant in xi over that field. All these values are nonzero by published irreducibility. The product has integral valuation; Frobenius conjugate tame roots have equal product valuations, and the orbit size for a root of order d is ord_d(p). If d>1, the latter is a multiple of ord_r(p) for each r|d prime. Thus under the order hypothesis every nonidentity orbit contributes an even integer. Do not assume each individual wild factor has integral valuation.

For a=1, xi!=1 with xi^p=1, put H_m=sum_{k=1}^m 1/k and
    S(X)=sum_{r=1}^{p-1} X^r sum_{j=0}^{m-1} 1/(jp+r).
Then A(xi)=p^h(H_m+p)+p^(h+1)S(xi). Since p does not divide m, S(1)=0 mod p and S'(1)=m(p-1) mod p !=0. At xi=1+pi, v_p(pi)=1/(p-1); the linear term is uniquely of smallest valuation, so v_p(S(xi))=1/(p-1). If v_p(H_m+p)<=1 the constant term dominates and the p-1 identical valuations give an even total.

For a>=2, indices divisible by p^a contribute exactly p^h H_m. The next layer consists of indices divisible by p^(a-1) but not p^a. It is p^(h+1) times an integral sum vanishing in the residue field: xi reduces to 1 and every nonzero denominator residue occurs m times. Constant and remaining terms have valuation at least h+2. Thus v_p(A(xi)-p^h H_m)>h+1. If v_p(H_m)<=1, each nontrivial identity-fiber value has valuation h+v_p(H_m); the number p^a-1 is even. Both cases give odd total discriminant valuation for odd a. For p=433 and m=M the certificate excludes v_p(H_M+p)>=2, but not v_p(H_M)>=2, so only a>=3 is left.

## Exact harmonic tree certificate

Let J_p={m>=1:v_p(H_m)>=1}; start with 0 as a root. For U(N)=sum_{1<=k<=N,p not dividing k} 1/k,
    H_(pB+r)=H_B/p+U(pB+r),    U(pB+r)=H_r mod p.
If B>=1 is not in J_p its children cannot enter J_p, since the first term has negative valuation and the second is integral. Otherwise child membership is exactly H_B/p+H_r=0 mod p. Enumerating every r in [0,p-1] (excluding child 0) and reaching an empty generation proves completeness by induction on base-p length. There is no heuristic truncation for closed trees.

Compute H_B mod p^K for p-integral H_B as follows. With h=floor(log_p B) (take h=0 for B=0),
    p^h H_B = sum_{j=0}^h p^(h-j) U(floor(B/p^j)).
Evaluate U(N) to precision K+j when used in summand j. This suffices for exact precision K+h before dividing by p^h. For N=pC+r expand
    1/(pt+s) = sum_{i=0}^{K-1} (-pt)^i s^(-i-1) mod p^K
for unit s. The complete block contribution is a product of a power sum over t=0,...,C-1 and a sum over s=1,...,p-1. The last block uses t=C and s<=r. Power sums T_i(C) satisfy
    (i+1) T_i(C)=C^(i+1)-sum_{j<i} binom(i+1,j)T_j(C)
by telescoping, with T_0(C)=C. The replay computes these as exact integers before reduction; no division by p in modular arithmetic is assumed valid.

For p=229,233,269,313 and all primes 1 mod 4 in 401..997 except 661, 46 trees close, at the depths and node counts specified in EXPECTED. The eight primes in 200..349 already included in #145 are omitted from the submitted replay to avoid duplicate claims. For p=661 a 3000-node cap stops after 3039 positive nodes and depth 45; a larger 10000-node/depth-80 run timed out. No theorem for 661.

Among positive p-free m=1 mod4 in the closed trees, only the seven records in EXCEPTIONS satisfy H_m=0 or -p mod p^2. (A node outside J_p cannot satisfy either.) All except the p=433 node violate the even-order hypothesis: the checker proves primality of the displayed divisor r by trial division and verifies r|m and p^oddpart(r-1)=1 mod r. This establishes odd order without factoring the rest of m. For p=433 the two certified divisors only exclude prime-power m; they are not claimed to have odd order.

## Additional leading-band filter

Modulo p, A=H_b(X)^(p^(h+a)) where H_b(X)=sum_{j=1}^b X^j/j over F_p: the only surviving coefficients have index divisible by p^(h+a). The reduction map identifies tame roots with finite-field roots and preserves order. A nonidentity tame orbit can contribute nonzero valuation only if H_b vanishes on its reduction. We only need to exclude those whose Frobenius degree is odd and whose multiplicative order is odd (since m is odd).

For a monic irreducible factor g of H_b(X)/X of odd degree d, its root alpha has norm (-1)^d g(0)=-g(0) to F_p. The exponent (p^d-1)/(p-1) is odd, so alpha has odd order iff its norm has odd order. Test the latter by raising -g(0) to the odd part of p-1. Exclude X-1, which belongs to the identity fiber. The replay reconstructs H_b(X)/X from its factors and checks irreducibility, then tests the norm of each odd-degree nonidentity factor. This is an exact certificate for all factors, not a sampling of roots. Under this filter all nonidentity orbits either are nonsingular or contribute even valuation. The identity calculation above then applies. This adds 32,48,36,40 safe bands respectively for the four primes; the exceptional p=233 node has leading digit 232 and cannot occur here.

## Verification and handoff

Local equivalent Python 3.13.5 exact harmonic computations completed the initial 200..349 sweep (0.72 s, 98956 KiB for that sweep), the 401..997 sweep, and the depth-70 follow-up for p=457,521,661,673,857. The 673 exceptional divisor 598141 was discovered with SymPy factorization; its primality and odd-order condition are simple independent trial division / modular-power checks in the committed replay. Independent finite-field factor-list scans with SymPy 1.14.0 produced the BANDS entries. The assembled committed replay has not been run from a fresh checkout. The expanded replay includes product and irreducibility assertions not executed in the initial factor-list scans; these must be run before accepting the band results.

    python3 Yamamura/Research/check_larger_one_mod_four_harmonic.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean/lake/elan not installed, and git ls-remote failed with "Could not resolve host: github.com". Cache, repository tests, Lean and verifier NOT RUN. First unresolved formal obligation is the whole wild-fiber norm belongs to an unramified extension and has integer valuation (#113/#121); then formalize the exact recurrence and finite certificates, connect to the discriminant bridge #117. The arithmetic proof of completeness relies on the replay closing the trees, not on a claim of general finiteness of J_p. Next mathematical goals: independently eliminate the p=433 residual or give a local squareclass witness, and replace the fixed finite list of primes with a uniform criterion. Odd-square degrees need unit squareclass or a different valuation witness, not this odd-exponent lemma.

No full proof or refutation, no graph promotion, no merge.
