# Complete p=83 semiprime and odd-power cofactor certificates

Primary role: mathematical research. Refs #1 (target/exploration), #125, #129, #135. No changes to Target, graph or active route. Candidate, not Lean-verified.

## Claims

1. For every prime q, disc(F_(83q)) is nonsquare. Via the published alternating containment this gives the symmetric Galois group.
2. For every prime q != 83 and every positive odd b, disc(F_(83 q^b)) is nonsquare.
3. In the orientation ord_q(83) even, for q != 83, odd q, odd positive a,b with b>=3, disc(F_(83^a q^b)) is nonsquare. For b=1 and a>=3, the same orientation works except possibly for the single candidate q=45003341974205589504520903594744563757566809845710741787. This exception is not asserted to be a counterexample or certified prime. No claim about the reverse orientation for a>=3.

Cases n not 1 mod 4 use the published result. All other cases below have odd n.

## Local parity reduction (as in #135)

Write n=m p^a, p odd, p not dividing m, n odd, h=floor(log_p m), A=p^(h+a)F_n. In the splitting field of X^n-1, write roots uniquely as eta xi, eta^m=1, xi^(p^a)=1. For eta!=1 the full product over xi is a nonzero integral element of the unramified field Q_p(mu_m): the product is invariant under the wild Galois action and nonzero by separability. Its valuation is integral and constant on Frobenius orbits. If ord_r(p) is even for every prime r|m, every nonidentity tame orbit has even size and contributes an even valuation.

For a=1, each xi!=1 has
A(xi)=p^h(H_m+p)+p^(h+1)S(xi),
S(X)=sum_(r=1)^(p-1) X^r sum_(b=0)^(m-1) 1/(bp+r).
S(1)=0 mod p, S'(1)=m(p-1) mod p !=0. Thus v_p(S(xi))=1/(p-1), and the fractional valuation cannot cancel the integral first term. The discriminant identity with the critical product then gives
v_p(D_n) = 1 + [v_p(H_m+p)>=2] mod 2.
For a>=2 the coefficient layers give v_p(A(xi)-p^h H_m)>h+1 (the complete next unit layer reduces to m times the sum of nonzero inverses, zero). If v_p(H_m)<=1, the identity-fiber valuation sum is (p^a-1)(h+v_p(H_m)), even, and v_p(D_n)=a mod 2.

For p,q both 3 mod 4, quadratic reciprocity forces exactly one of (p/q),(q/p) negative; that orientation has the required even tame order, also for arbitrary positive powers of the tame prime. This is sufficient, not necessary.

## Integral Newton coefficients: exact and faster evaluation

Define f(B)=sum_(s=1)^(p-1) (pB+s)^(-1), and U(pB)=sum_(i<=pB,p not dividing i) 1/i. The geometric expansion of each inverse gives f(B)=sum_(t>=0) a_t B^t in Z_p, with v_p(a_t)>=t. For j>=1, Delta^(j-1) B^t at B=0 is (j-1)! times a Stirling number, and vanishes for t<j-1. Therefore
v_p(Delta^(j-1) f(0)) >= j-1+v_p((j-1)!),
c_j := Delta^(j-1) f(0)/j! in Z_p,
v_p(c_j)>=j-1-v_p(j)>=0.
The finite-difference and hockey-stick identity from #135 now becomes
U(pB) = sum_(j=1)^K c_j (B)_j mod p^K,
where (B)_j=B(B-1)...(B-j+1). Terms j>K have binomial(B,j) Delta^(j-1) f(0)=0 mod p^K, regardless of the valuation of c_j alone. For each lower precision k<=K we may likewise truncate at k. Compute all finite differences modulo p^(K+v_p(K!)), then divide the exact p-power in j! and invert only the unit part modulo p^K. This is legitimate because the differences have the required divisibility. Horner evaluation in the falling-factorial basis uses B mod p^k and modular products only, unlike exact huge binomial coefficients.

Tree recursion: H_(pB+r)=H_B/p+U(pB+r), 0<=r<p. If v_p(H_B)<=0 and B>=1 then no child belongs to J_p={B>=1:v_p(H_B)>=1}. Otherwise a child is in J_p exactly if H_B/p+H_r=0 mod p, since full unit blocks vanish mod p. Initialize all positive r<p with H_r=0 mod p. Store H_B mod p^k at each node and descend modulo p^(k-1). Every positive member of J_p has its parent in J_p, except the initial one-digit nodes. Termination by an empty generation proves completeness, not just bounded search. K=340 gives empty generation 339; 43038 distinct nodes, matching the published enumeration of Carofiglio–Cherubini–Gambini (2026). The tree itself is known; the new computation is the exhaustive Yamamura exception filtering with modular integral Newton coefficients.

## Forward orientation and odd-power extension

For p=83, the complete tree gives 143 nodes m=3 mod 4 with H_m=-83 mod 83^2. Of these, 120 have a proper odd divisor below 1000 and the remaining 23 fail the necessary Euler congruence 83^((m-1)/2)=-1 mod m for a prime m with (83/m)=-1. This excludes every prime cofactor in the forward orientation, without any probable-prime test.

All 143 nodes also fail to be a nontrivial odd perfect power. To check this, test all odd prime exponents e<=bit_length(m) and perform exact integer binary root search; every odd exponent >1 has an odd prime divisor and any base >=2 bounds e by the bit length. This handles every cofactor q^b for odd b>=3 in the forward orientation. No unbounded search over q or b is needed.

For a>=3 odd the relevant obstruction is v_83(H_m)>=2. The 149 nodes with m=3 mod 4, 83 not dividing m, H_m=0 mod 83^2 contain no odd perfect powers. This gives claim 3 for b>=3. For b=1, 118 candidates have small proper divisors and 30 fail Euler, leaving one explicitly printed candidate. Do not infer universal coverage of this orientation for b=1 or any reverse orientation with a>=3.

## Reverse orientation and diagonal

H_83 = 3672441655127796364812512959533039359 / 734184632222154704090370027645633600.
Its reduced numerator factors exactly as 109 * 366599 * 3313251055559 * 27738488095416011. The script checks the complete factorization and deterministic recursive Lucas certificates for large primes (trial division for small primes). In the reverse orientation with a=1 and q!=83, a failure requires q^2 | N+qD and (q/83)=-1, q=3 mod 4. The only eligible factor is q=366599; the residue is 125313436373, nonzero. When the ramified exponent b>=3 is odd, the squarefree numerator directly gives v_q(H_83)<=1. This proves claim 2.

For q=83 and n=6889, use the second-band certificate from #135 with ell=Q=2339. We have 2Q<=n<3Q, n<ell Q, ell prime not dividing n, and
u=n(2^n+1)/3 mod ell =77, u^((ell-1)/2)=-1 mod ell.
Indeed Q F_n mod ell = X^Q+X^(2Q)/2 and Frobenius permutes n-th roots. The product over nonidentity n-th roots gives squareclass u (all normalization powers and 2^(n-1) are squares), proving nonsquareness. No assertion for even powers 83^(b+1) with odd b>=3.

## Verification / handoff

Python 3.13.5 standard-library exact replay:
- python3 Yamamura/Research/check_p83_harmonic_tree.py — PASS, 49 direct unit-sum checks, complete 43038-node tree, 143 exceptions excluded, recursive Lucas and diagonal residue checks, wall 17.42s, peak RSS 111760 KiB.
- python3 Yamamura/Research/check_p83_odd_powers.py — PASS, exact odd-perfect-power search on both sets, deep Euler filter, wall 17.98s, peak RSS 109068 KiB.
Equivalent local standalone files executed; repository checkout not executed. No probabilistic primality assumption in claims 1–3. Lean, lake, elan unavailable; cache, repository unit tests and verifier NOT RUN. First unresolved formal goal: p-integrality of Delta^(j-1) f(0)/j! using the Stirling identity and p-adic geometric expansion; next modular Horner identity/tree completeness and the local norm bridge #125/#117. In a Lean-equipped checkout run:
    lake exe cache get
    python3 Yamamura/Research/check_p83_harmonic_tree.py
    python3 Yamamura/Research/check_p83_odd_powers.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
Universal pointwise odd-square discriminant nonsquareness and arbitrary prime cofactors remain unresolved. This is a mathematical candidate, not a formal result or a proof of the full conjecture.

References: #125/#129/#135, Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, https://math.colgate.edu/~integers/z39/z39.pdf; Carofiglio–Cherubini–Gambini, Bull. Aust. Math. Soc. 113 (2026), 15–25, https://arxiv.org/abs/2503.15714.
