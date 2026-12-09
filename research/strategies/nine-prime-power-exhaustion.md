# All odd prime exponents in the 9q^a family

Refs #1 (target/exploration), #28 (small kernels), #40 (strict ramified comparison), #54 (discriminant), #90 (exponent one), #117 (Galois bridge). Primary role: mathematical research. Candidate proof, not Lean checked. No target, graph, or active-route edits.

## Claims

1. For every prime q and every positive odd integer a, disc(F_(9 q^a)) is nonsquare. Together with published alternating containment this proves the corresponding Yamamura instances. (The exponent-one family overlaps #90; the unbounded odd exponents are the delta.)
2. For q in {37,229,367,7129,98481394090065580021}, ALL positive exponents a satisfy the same nonsquareness statement, including the square degrees with even a.
3. For every odd n=d t²≡1 mod4, d squarefree, 1<d<=6000 and n>=16,000,000,000, disc(F_n) is nonsquare. This is an explicit small-kernel criterion complementary to #28, not a replacement for its asymptotic growing-kernel bound.

## First-band analytic exhaustion

Write G_n=1+X+...+X^(n-1) and F_n=1+sum X^k/k. Since F_n'=G_n and lc(F_n)=1/n, disc(F_n)=(-1)^(n(n-1)/2) n Res(G_n,F_n). For n=1 mod4 and prime p with n/2<p<=n, pF_n reduces to X^p in F_p[X], giving Res(G_n,pF_n)=1 mod p, even if G_n is inseparable. Therefore [disc(F_n)] is nonsquare if (n/p)=-1. The same argument holds with p replaced in the scaling and band by p^e.

For odd n=d t²=1 mod4 the odd squarefree kernel d=1 mod4, and if d>1 the Jacobi character modulo d is nonprincipal: choose a nonresidue at one prime divisor and residues at every other via CRT. Let r be a reduced residue with (r/d)=-1. Use Bennett, Martin, O'Bryant and Rechnitzer, *Explicit bounds for primes in arithmetic progressions*, Illinois J. Math. 62 (2018), Theorem 1.2 together with (1.10),(1.11), https://arxiv.org/pdf/1802.00085 (pp. 4–5 of arXiv v3). For 3<=d<=6000 and y>=8e9, it gives

    |theta(y;d,r)-y/phi(d)| < y/(840 log y).

Take x=n/2>=8e9. Then
    theta(2x;d,r)-theta(x;d,r)
    > x/phi(d) - 3x/(840 log x) > 0,
because log x>22 and 3*6000<840*22. (For an elementary rational check of log x>22, use e<11/4 and (11/4)^22<8e9.) Thus there is a prime x<p<=2x in the chosen residue. Quadratic reciprocity gives (d/p)=(p/d)=-1 (d=1 mod4); p cannot divide t since p>n/2 and t<=sqrt(n). This proves claim 3 unconditionally using the cited analytic theorem. It is not a new PNT result. The lower threshold is deliberately conservative.

## Exact ramified squareclass at q>9

Set T=Res(G_9,H_9(X)), H_9(X)=sum_(j=1)^9 X^j/j, C=H_9(1). Direct determinant computation gives

    T=N/2520^8, N=37*229*367*Q, Q=98481394090065580021;
    C=7129/2520.

These agree with X(9),Y(9) in Cullinan–Gajek-Leonard §5, https://math.colgate.edu/~integers/z39/z39.pdf. The checker proves the exact integer determinant, factor primality (Lucas certificate for Q), and C directly. In particular v_q(T),v_q(C)<=1 for every prime q>9.

For a>=2, put n=9q^a, A=q^a F_n. For each n-th root eta xi with eta^9=1 and xi^(q^a)=1, in a finite extension of Q_q normalize v(q)=1. Eta lies in an unramified extension and xi reduces to 1. The terms indexed by multiples of q^a in A give H_9(eta^(q^a)); the next layer is q times
    S=sum_(j<=9q,q∤j) (eta xi)^(q^(a-1)j)/j.
Modulo the maximal ideal, its residue is
    (sum_(r=1)^(q-1) beta^r/r) * (sum_(b=0)^8 beta^(qb)),
where beta is the residue of eta^(q^(a-1)). If eta!=1 the second factor vanishes (9 is coprime to q); if eta=1 the first factor vanishes by inverse pairing. The constant and all remaining layers have valuation >=2. Hence v(A(eta xi)-H_9(eta^(q^a)))>1.

Every tame root value is integral in an unramified extension, and its valuation is at most one: at eta=1 use v(C)<=1, elsewhere the valuations sum to v(T)<=1. Thus the ratio A(eta xi)/H_9(eta^(q^a)) reduces to 1, including at singular tame roots. Multiplying over all roots except 1 gives
    Res(G_n,A)/(T^(q^a) C^(q^a-1)) in 1+q Z_q.
The ratio is a square by Hensel (q odd). For n=1 mod4 the scaling q^(a(n-1)) is a square and 9 is a square, so
    [disc(F_n)] = [q^a T] in Q_q^*/Q_q^{*2}.
This is a specialization of #40 with its depth hypothesis discharged for every q>9, not a new general wild-layer theorem.

For q not dividing N, every odd a>=3 is certified by odd valuation, irrespective of q dividing C. For even a>=2, the exact criterion at q is v_q(T) odd or the normalized unit of T nonsquare. At the five primes singled out above the units and valuation are:

|q|v_q(T)|T/q^v mod q|quadratic character|
|---:|---:|---:|---:|
|37|1|11|+1|
|229|1|82|+1|
|367|1|336|-1|
|Q|1|41632135736592910782|-1|
|7129|0|2860|-1|

Consequently all even exponents of these five primes are settled, and for Q all odd a>=3 are settled by its nonresidue unit. For 37 and 229 the local squareclass really is square for odd a>=3, so this avenue does not suffice there. The analytic criterion above completes those two exceptional odd-exponent towers. For q=367 and odd a the degree is 3 mod4 and the published Theorem 1 applies.

## Exhausting the remaining finite cases

For q=2, or q=3,7 and a odd, use the published Theorem 1 (degrees 0,2,3 mod4 or odd prime powers). For q=5,37,229 odd a, use claim 3 above for n>=16e9. The following first-band prime witnesses exhaust the smaller exponents:

|q|a|p|
|---:|---:|---:|
|5|1|23|
|5|3|563|
|5|5|14083|
|5|7|351563|
|5|9|8789113|
|5|11|219726587|
|5|13|5493164153|
|37|1|167|
|37|3|227951|
|37|5|312047807|
|229|1|1031|
|229|3|54040453|

For a=1, q>9 outside {37,229,367,Q,7129}, use Theorem 5 of the published paper (or direct reduction with v_q(T)=v_q(C)=0). For q=7129 and a=1 the same strict comparison as above with H_9+q works: its nonidentity values are units and its identity value is q(2521/2520), valuation 1. Thus the product squareclass has odd valuation. For Q and a=1, use #90's first-band certificate p=11,e=20: 11^20<=9Q<2*11^20, 9Q mod11=2. The q=367 a=1 case has degree 3 mod4. This exhausts claim 1; together with the even-exponent unit table it proves claim 2.

## Replay and handoff

Run node Yamamura/Research/nine_prime_power_exhaustion.js. An equivalent hosted V8 BigInt replay passed: 8x8 exact Bareiss determinant, harmonic numerator, Lucas certificate base 6 with complete Q-1 factorization, five exact local units, twelve finite first-band prime witnesses via trial division, Q exponent-one witness and rational threshold inequalities. The certificate includes explicit finite-exponent coverage checks. Python/SymPy was used to discover the small prime witnesses, not as a primality oracle in the replay. Standalone Node was not run. Lean/lake not installed; git clone DNS failed. Lean, cache, standard tests, verify.py NOT RUN. No formal declarations or graph links claimed. First formal goal: strict valuation comparison for tame/wild decomposition in #40, then exact determinant and first-band certificate. Analytic completion additionally needs the explicit PNT for APs, not available as a checked theorem here. Next: lake exe cache get; node Yamamura/Research/nine_prime_power_exhaustion.js; python3 -m unittest discover -s tests; python3 scripts/verify.py.

Remaining: for q>9 not dividing N with even a, this particular local criterion is square whenever (N/q)=+1. Approximately half of primes fall in that class by the nonprincipal quadratic character and Dirichlet; no claim that these degrees refute Yamamura. General odd square degrees and arbitrary growing squarefree kernels remain unresolved. No new route selected, no full conjecture proof, no literature-priority claim.
