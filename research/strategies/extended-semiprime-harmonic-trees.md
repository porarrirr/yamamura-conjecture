# Four further complete semiprime families and a finite-difference harmonic tree

Role: mathematical research; #1, target/exploration. Extends #125 (semiprime reciprocity), using the same local norm mechanism as #113/#116/#121; does not claim that mechanism as new. No graph, target, or route changes. Mathematical proof candidate, not Lean-verified.

## Exact claims

For every prime q and p in {103,107,127,131}, the rational discriminant of F_(pq) is not a square. Consequently, by the published alternating-group containment, Gal(F_(pq)/Q) is S_(pq). No upper bound on q. The new mathematical delta is four complete fixed-prime families, a finite-difference tree certificate completing the substantially deeper 127 tree, and four all-odd-exponent composite-cofactor families.

More generally, for p in {103,107,131,139}, n=m p^a, m positive odd and coprime to p, a positive odd, and ord_r(p) even for every prime r dividing m, the discriminant is nonsquare. This last statement includes m=1. It does not give an all-prime-cofactor theorem for p=139.

A general corollary: call a prime p>=5 harmonic when J_p={p-1,p(p-1),p^2-1}, where J_p consists of the positive integers m with v_p(H_m)>=1. If p is harmonic, the composite-cofactor criterion above holds for all such m and odd a. In particular, for distinct harmonic primes p,q both 3 mod 4 and all positive odd a,b, the degrees p^a q^b satisfy Yamamura, since quadratic reciprocity supplies an even-order orientation. The same argument works for two arbitrary distinct harmonic primes if either multiplicative order is even. This is conditional on the indicated primes being harmonic, not a claim that there are infinitely many harmonic primes. The latter is an open question in the cited literature.

## Local parity proof (independent restatement of shared lemma)

Set H_m=sum_(k=1)^m 1/k, n=m p^a, h=floor(log_p m), A=p^(h+a)F_n. In the splitting field of X^n-1 with normalized v(p)=1, every n-th root uniquely decomposes as eta xi, eta^m=1 and xi^(p^a)=1. The field K=Q_p(mu_m) is unramified because p does not divide m. For each eta!=1 the entire wild-fiber product B_eta=Res_X(X^(p^a)-1,A(eta X)) belongs to K and is integral and nonzero. Nonzero follows from separability of F_n and F'_n=(X^n-1)/(X-1). Under Frobenius, each such product has constant integral valuation. An orbit of exact tame order d has length ord_d(p), even if ord_r(p) is even for each prime r|m. Thus the sum of valuations of all nonidentity tame fibers is even, with no shallow-depth hypothesis.

Only the identity tame fiber remains. For a=1 and xi!=1 in mu_p,
A(xi)=p^h(H_m+p)+p^(h+1)S(xi),
S(X)=sum_(r=1)^(p-1) X^r sum_(b=0)^(m-1) 1/(bp+r).
The coefficients are integral; S(1)=0 mod p and S'(1)=m(p-1) mod p !=0. Since v(xi-1)=1/(p-1), Taylor expansion gives v(S(xi))=1/(p-1) (the linear term is uniquely minimal). The first summand has integral valuation and cannot cancel the fractional valuation of the second. Thus the identity contribution is even when v_p(H_m+p)<=1 and odd otherwise. The discriminant formula D_n=(-1)^(n(n-1)/2)n p^(-(h+a)(n-1)) Res(G_n,A) yields
v_p(D_n) = 1 + [v_p(H_m+p)>=2] mod 2
for a=1.

For a>=2, split coefficient indices by p-valuation. Terms divisible by p^a sum exactly to p^h H_m at each xi^(p^a)=1. The next layer has valuation at least h+1 and vanishes after dividing by p^(h+1) and reducing modulo the maximal ideal, because the unit denominators occur m times per nonzero residue class and xi reduces to 1. Lower layers and the constant have valuation >=h+2. Therefore v(A(xi)-p^h H_m)>h+1. If v_p(H_m)<=1, every nontrivial xi contributes h+v_p(H_m), so the identity-fiber sum (p^a-1)(h+v_p(H_m)) is even. When a is odd the discriminant valuation is odd. For p harmonic, all three elements of J_p are even, so every odd m has v_p(H_m)<=0 and both conditions hold. For the two-prime-power corollary, ord_(q^b)(p) is a multiple of ord_q(p), and the prime-to-p cofactor is odd.

## Finite-difference harmonic certificate

Write U(N)=sum_(1<=i<=N,p not dividing i) 1/i. Exact decomposition:
H_(pB+r)=H_B/p+U(pB+r), 0<=r<p.
If B>=1 and v_p(H_B)<=0, the first term has negative valuation and U is integral, hence no child belongs to J_p. If B is a positive node, the child belongs exactly when H_B/p+H_r=0 mod p, since every complete block of unit residues has zero sum modulo p.

To compute high-precision U(pB) without Faulhaber coefficients or division in a modular ring, define f(b)=sum_(s=1)^(p-1) 1/(pb+s). For every K>=1, the finite geometric series for (pb+s)^(-1) gives f(b) modulo p^K as a polynomial in b of degree at most K-1 over Z/p^K Z. Its Kth forward difference is zero. Newton's finite difference identity, valid for polynomials evaluated at nonnegative integers over any ring with integer binomial multipliers, gives
f(b) = sum_(j=0)^(K-1) binom(b,j) Delta^j f(0) mod p^K.
One proof is the binomial inversion identity for arbitrary sequences, then use Delta^j f=0 for j>=K. The hockey-stick identity then yields
U(pB)=sum_(j=1)^K binom(B,j) Delta^(j-1) f(0) mod p^K.
All binomial coefficients are computed as exact integers before reduction. Reduction to any lower precision k permits truncation at k. This avoids inverting j! modulo p, even for k>=p. The partial block U(pB+r)-U(pB) is computed via a batch inverse of all p-1 denominators, which are all units. At a node stored modulo p^k, its children are computed modulo p^(k-1), exactly enough for the division by p. Thus each search completes only when a generation is empty, never because a precision budget is exhausted. The script explicitly distinguishes the two.

| p | extinction generation | total positive nodes | odd m=3 mod4 with H_m=-p mod p^2 | eligible prime by Euler test | p-free m=3 mod4 with H_m=0 mod p^2 |
|---:|---:|---:|---:|---:|---:|
|103|14|63|0|0|0|
|107|3|3|0|0|0|
|127|146|3515|10|0|9|
|131|4|7|0|0|0|
|139|3|3|0|0|0|

For 127 the 10 nodes fail the necessary Euler condition 127^((m-1)/2)=-1 mod m for a prime cofactor with (127/m)=-1; no unproved primality testing is needed. The 9 deeper nodes prevent extending the unrestricted composite-cofactor tower claim to p=127 by this test. At p=83 the deliberately bounded precision 17 run covered 99 positive nodes in levels 1 through 16 and did not terminate. We do not claim its completion. The 2025/2026 literature reports J_83 has 43038 nodes with extinction generation 339, and J_127 has 3515 nodes with extinction generation 146; our independent full 127 computation agrees. The underlying harmonic tree recursion is classical, not a new result. The finite-difference evaluation is an elementary alternative to the Vandermonde method described there.

For p=103,107,131,139 the two columns of bad congruences are empty, so the all-odd-exponent composite-cofactor theorem follows; when m=1 mod4, n=3 mod4 is already covered by the published sign result.

## Reverse orientation and equal-prime cases

For distinct p,q both 3 mod4, exactly one Legendre symbol (p/q),(q/p) is negative. The forward orientation is ruled out above. In the reverse orientation, a failure requires v_q(H_p+q)>=2, hence q|N where H_p=N/D reduced, and q^2|(N+qD). The accompanying script certifies the complete harmonic numerator factorizations for p=103,107,127,131, including a 56-digit prime for p=127. Recursive Lucas certificates use full factorizations of n-1 and a base a with a^(n-1)=1 mod n and gcd(a^((n-1)/r)-1,n)=1 for every prime r|n-1. For any prime divisor l of n, the order of a modulo l is therefore n-1, forcing l>=n; trial division certifies the small leaves. The only eligible reverse candidates and residues are:
- p=103, q=140296767067462385248181758419325329763, residue 10393003158068590334839469475515145509484871801213433106930763771443562429927.
- p=107, q=3110651, residue 398353077711.
Both residues are nonzero. There are no eligible reverse candidates for 127 or 131. The composite residual for 139 is not fully factored, so no all-q claim there.

For n=p^2 choose l!=p and Q=l^e satisfying 2Q<=n<3Q and n<lQ. Then Q F_n mod l equals X^Q+X^(2Q)/2. Frobenius permutes the nonidentity n-th roots since l does not divide n. Since n odd, the product of these roots is 1, and product_(z^n=1,z!=1)(1+z/2)=(2^n+1)/(3*2^(n-1)). The denominator and normalization Q^(n-1) are squares, so the nonzero nonresidue u=n(2^n+1)/3 mod l suffices. Exact witnesses: (p,l,Q,u)=(103,61,3721,7),(107,71,5041,31),(127,83,6889,66),(131,5737,5737,5132). If q=2 or q=1 mod4, the known result for n!=1 mod4 applies.

## Replay and limitations

Run python3 Yamamura/Research/check_semiprime_extended_trees.py.
The equivalent local script passed with Python 3, standard library only: 3591 nodes in five completed trees, 99 nodes in bounded 83 tree, 222 direct unit-sum/rational harmonic controls, 89 distinct certified primes, 33 large recursive Lucas nodes, 10 Euler exclusions and four square witnesses. Wall 4.55 s, peak RSS 97156 KiB. Discovery used SymPy factorint; the replay does not depend on SymPy or probable-prime tests. The script uses Python assertions; do not run with -O.

Lean/lake/elan not available. Lean/cache/standard unit tests/verify.py NOT RUN. First formal obligation: Newton finite-difference identity and exact harmonic tree completeness; next link with unramified orbit norm parity and identity-fiber proof in #125 and the general discriminant-to-Galois bridge #117. The next commands in a Lean-equipped checkout are:
    lake exe cache get
    python3 Yamamura/Research/check_semiprime_extended_trees.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining mathematical obstacles: universal odd-square-degree witnesses and semiprimes with arbitrary prime factors (no assumption that all relevant harmonic congruences fail). The harmonic-prime infinitude conjecture is not used. No target, proof graph, or active route change. No full proof or refutation.

References: Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, https://math.colgate.edu/~integers/z39/z39.pdf; Carofiglio–Cherubini–Gambini, Bull. Aust. Math. Soc. 113 (2026), 15–25, DOI 10.1017/S0004972725100154, https://arxiv.org/abs/2503.15714, especially Observations 2.1 and 2.3; #125, #113, #116, #121, #117.
