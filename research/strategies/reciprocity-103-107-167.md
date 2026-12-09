# Three additional fixed-prime families via complete harmonic trees

Refs #1 (target/exploration), #125, #113, #116, #118, #121, #54, #117.
Primary role: mathematical research; orbit valuation parity arithmetic is Lean verified, while wild-fiber valuation integrality is not. Candidate proof, not Lean-verified.
The local parity reduction overlaps #125; the new delta is the three fixed primes, the 592-node complete tree certificates, and the mixed n-1/n+1 deterministic primality certificate. No target, graph, or active route edits.

## Claims

For every prime q and p in {103,107,167}, disc(F_(pq)) is nonsquare in Q. In addition, for every such p, every positive odd a and odd m coprime to p such that ord_r(p) is even for every prime r dividing m, disc(F_(m p^a)) is nonsquare. By the published alternating-group containment these imply the corresponding Yamamura instances. The second claim includes composite cofactors with no degree bound. Cases n not congruent to 1 mod 4 are already covered in the published literature, and prime degrees are known.

## Local reduction, with hypotheses

Write H_m=sum_(i=1)^m 1/i, G_n=(X^n-1)/(X-1), h=floor(log_p m), n=m p^a, A=p^(h+a)F_n. For odd n the discriminant identity gives

    disc(F_n)=(-1)^(n(n-1)/2) n p^(-(h+a)(n-1)) Res(G_n,A).

This follows from F'_n=G_n and the leading coefficient 1/n. All coefficients of A are p-integral. By the published irreducibility/separability results no critical evaluation is zero. Every n-th root splits uniquely as eta xi where eta^m=1, xi^(p^a)=1. For eta!=1, the product of A(eta xi) over all xi lies in the unramified field Q_p(eta) because it is Res_X(X^(p^a)-1,A(eta X)); its valuation is integral. Frobenius conjugates have the same valuation, and their orbit length is ord_d(p) for d the order of eta. If all ord_r(p) for primes r|m are even, every such orbit has even length. Thus only the eta=1 fiber can affect parity.

For a=1 and xi^p=1, group the indices not divisible by p:

    A(xi)=p^h(H_m+p)+p^(h+1) S(xi),
    S(X)=sum_(r=1)^(p-1) X^r sum_(b=0)^(m-1) 1/(bp+r).

Here S(1)=0 modulo p and S'(1)=m(p-1) modulo p is nonzero. For xi!=1, v_p(xi-1)=1/(p-1), so in the Taylor expansion of S the linear term uniquely minimizes valuation. The second summand of A has fractional valuation h+1+1/(p-1); the first has integral valuation. They cannot cancel. Summing over the p-1 nontrivial xi yields the parity

    v_p(disc(F_(mp))) = 1 + [v_p(H_m+p)>=2] (mod 2).

For a>=2, the coefficient layer with v_p(index)=a gives p^h H_m on the identity fiber. The layer with v_p(index)=a-1 has an extra factor p and its reduction after dividing by p^(h+1) is m sum_(r=1)^(p-1) 1/r=0. All remaining layers, and the constant p^(h+a), have valuation >=h+2. Therefore v_p(A(xi)-p^h H_m)>h+1. If v_p(H_m)<=1, each nontrivial xi contributes h+v_p(H_m), an integer, and there are p^a-1 such roots. Thus for odd a the discriminant has odd valuation. This argument requires m coprime to p and makes no assumptions on depths of nonidentity singularities.

## Complete tree and arithmetic evidence

In the hard class n=1 mod4, p=3 mod4 and a odd imply m=3 mod4. Write U(N)=sum_(1<=k<=N,p not dividing k) 1/k. The exact recurrence

    H_(pB+r)=H_B/p+U(pB+r),    U(pB+r)=H_r mod p

shows that any positive-valuation node with B>=1 must have a positive-valuation parent. Starting with all 1<=m<p for which H_m=0 mod p, a child pB+r is eligible iff H_B/p+H_r=0 mod p. The script computes p^h H_m mod p^(h+2) via grouping indices by p-valuation, with complete blocks of inverses expanded by the finite geometric identity modulo p^K. Dividing by p^h yields H_m mod p^2 for each eligible node. The loop has a safety limit that raises an exception (not a successful result); all three trees reach an empty generation before that limit.

|p|nodes|nonempty generations|p-free m=3 mod4 with H_m=0 or -p mod p^2|
|---:|---:|---:|---|
|103|63|13|none|
|107|3|2|none|
|167|526|48|none|

This proves the arithmetic hypothesis for every eligible m, not just m below a numerical cutoff, and discharges the second claim under the local reduction. In particular it rules out v_p(H_m+p)>=2 for a=1 and v_p(H_m)>=2 for a>=3.

For distinct primes p,q both 3 mod4, reciprocity gives exactly one orientation with Legendre symbol (p/q)=-1, hence ord_q(p) even, or the reverse orientation. The tree handles the first. In the reverse orientation a failure requires q dividing the reduced numerator N of H_p and q^2 dividing N+qD where D is its denominator. Exact complete factorizations are:

* H_103 numerator = 659 * 1637 * 140296767067462385248181758419325329763.
* H_107 numerator = 114713 * 3110651 * 5006069 * 45658337414758411992375293261.
* H_167 numerator = 468004647451667045281287151037120677703594097905225583264717682562992621, prime and 1 mod4.

The only reverse oriented exceptional prime candidates (q=3 mod4 and (q/p)=-1) are respectively 140296767067462385248181758419325329763 and 3110651, and none for 167. Their N+qD residues mod q^2 are respectively 10393003158068590334839469475515145509484871801213433106930763771443562429927 and 398353077711, both nonzero.

The 66 distinct primes in the replay are certified by trial division or recursive Lucas tests. The large 167 numerator's n-1 contains the 51-digit prime B=486300457796473897606592192268643805003169134408143. Attempting a complete B-1 factorization left a composite residual 115260120721662029790882580040903781491951 (no primality claim). Instead use B+1=2^4 * 33797 * 3650380171 * 246359008392539338271108677208386507.

Here is the deterministic n+1 certificate proof. For an odd integer N coprime to 10, let U_k be Fibonacci numbers. Suppose the prime factorization of N+1 is certified, U_(N+1)=0 mod N, and gcd(U_((N+1)/r),N)=1 for every prime r|N+1. For any prime l|N, l is neither 2 nor 5. In F_(l^2), the roots alpha,beta of X^2-X-1 are distinct nonzero and U_k=(alpha^k-beta^k)/(alpha-beta). Thus alpha/beta has exact order N+1 (the gcd conditions exclude every proper divisor). Frobenius fixes both roots or exchanges them, so the order divides l-1 or l+1. Hence l+1>=N+1, i.e. l>=N, and N must be prime. The script verifies the Fibonacci modular values by binary matrix powers, and recursively verifies the factors of B+1 using the usual n-1 order certificates. The top numerator is then proved prime by the ordinary Lucas n-1 criterion with base 11. No probable-prime oracle is used in replay.

For the squares p=q, the second-band identity (as in #125/#92) supplies an independent local nonresidue witness. For auxiliary prime l>3, l not dividing n and Q=l^e, e>=1, 2Q<=n<3Q, Q the largest l-power <=n, Q F_n mod l equals X^Q+X^(2Q)/2. Frobenius permutes the nonidentity n-th roots, whose product is 1 for odd n. Their product of (1+z/2) is (2^n+1)/(3*2^(n-1)). The sign is positive for square n odd. Thus a nonzero nonresidue u=n(2^n+1)/3 mod l proves nonsquareness. The exact witnesses are

| n | l | Q | u |
|---:|---:|---:|---:|
|10609|61|3721|7|
|11449|71|5041|31|
|27889|23|12167|20|

Each modular exponentiation is checked by the replay.

## Reproduction, limitations and handoff

Run python3 Yamamura/Research/check_reciprocity_103_107_167.py. Equivalent full script locally passed all three complete trees, all numerator factorizations and 66 distinct prime certificates, 1131 direct harmonic checks, three second-band witnesses. Wall 10.09 s, peak RSS 110872 KiB. Discovery used SymPy for factor proposals; the certificate itself uses only Python integers and fractions. Exploration of p=127 hit the 50-generation safety limit; no coverage asserted. The initial 83/103/etc combined scan timed out; no additional result claimed. A separate p=167 replay reached empty generation 49 (48 nonempty generations).

Lean/lake/elan not available in the execution environment; cache, repository unit tests, Lean verification and verifier NOT RUN. First formal obligation: whole-fiber norm integrality and even orbit length parity, then the harmonic recurrence and finite tree closure. The n+1 certificate also needs formalization of the order argument in the finite field. For a Lean-enabled checkout:

    lake exe cache get
    python3 Yamamura/Research/check_reciprocity_103_107_167.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The full arbitrary-degree conjecture is still open. In particular the odd square degrees and pairs of primes 1 mod4 with odd multiplicative orders in both orientations are not resolved by this extension. A promising next target is a general obstruction to simultaneous odd-order singularities or a degree-dependent nonresidue criterion for odd squares. No formal/linked graph promotion and no route selection. Published reduction: Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, https://math.colgate.edu/~integers/z39/z39.pdf. No claim of literature priority.
