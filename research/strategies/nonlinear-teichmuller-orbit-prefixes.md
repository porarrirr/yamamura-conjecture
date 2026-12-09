# Nonlinear unramified singular orbit prefixes and degree-sensitive branching

Refs #1 (target/exploration), #11/#77/#165/#199, #151. Primary role: mathematical research. Candidate prose proof and exact finite certificate; no formal or linked promotion. Target, graph and route unchanged.

## New delta

For odd n, prime p not dividing n, e>=2 and m=floor(n/p^e) in [1,p-1], a nonidentity root of H_m over a finite residue extension can be treated by the same prefix method as a linear root, provided one keeps Frobenius conjugacy. This removes the three nonlinear cubic obligations singled out in #199 (p=43, m=6,16,22): each activated cubic has valuation exactly one at each root, for every second digit. The certificate additionally establishes valuation one for all 25 tested nonlinear odd-degree, odd-order orbits in 20 specified bands, including degree five and degree nineteen.

The general degree-sensitive branching bound below is stronger than the degree-independent bound of #165 when the residue degree is large. It is an all-depth statement, not an empirical assumption that nonlinear orbits always exit at depth two.

## 1. Exact local reduction

Write F_n=1+sum_{j=1}^n X^j/j, G_n=(X^n-1)/(X-1), A=p^e F_n, and H_m=sum_{j=1}^m X^j/j over F_p. The derivative of F_n is G_n and its leading coefficient is 1/n. The resultant identity gives

    v_p(disc F_n) = v_p(Res(G_n,A)) - e(n-1)

because p does not divide n; the sign of the discriminant is irrelevant to this valuation. Also A mod p = H_m^(p^e), since only indices j divisible by p^e survive. G_n mod p is separable, with nonidentity n-th roots of unity. Each root lifts to a unique root of unity in an unramified extension. If a monic irreducible factor g of H_m has residue degree d and root alpha of exact odd order N>1, it contributes precisely when N divides n. Its roots are conjugate, hence the total contribution is d times v_p(A(z)), where z is the Teichmueller lift of alpha. Repeated factors of H_m do not multiply this contribution. Even-degree orbits contribute even parity, regardless of their valuations. Factors X and X-1 cannot be activated under p not dividing n. The nonvanishing of A at these roots follows from separability/nonvanishing in #151, or from the Enestrom-Kakeya bound on F_n.

This argument handles all odd n, not only n=1 mod 4. The hypotheses p not dividing n and e>=2 are essential for the certificates below.

## 2. Frobenius-corrected prefix

Let O be the ring of integers of the unramified degree-d extension of Q_p, and sigma its Frobenius automorphism. Thus sigma(z)=z^p. For 1<=k<=e and D=floor(n/p^(e-k+1)) define

    T_k(D,z)=p^(k-1) sum_{1<=j<=D} z^j/j.

Since D<p^k all terms are integral. Terms of A whose denominator index is not divisible by p^(e-k+1) vanish mod p^k, as does the constant p^e. Substitute j=p^(e-k+1)i in the remaining sum, to obtain

    A(z) = T_k(D, sigma^(e-k+1)(z)) mod p^k
         = sigma^(e-k+1)(T_k(D,z)) mod p^k.

The second equality holds because sigma fixes rational scalars. Thus a nonzero prefix modulo p^k certifies the exact valuation (<k), and the Frobenius conjugate of the first nonzero divided residue has the same field norm. It is incorrect to replace z^p by z for a nonlinear root.

For a child digit b in [0,p-1], the exact recursion is

    T_(k+1)(pD+b,z)
      = sigma(T_k(D,z)) + p^k sum_{1<=j<=pD+b, p not dividing j} z^j/j.

Therefore a zero child has a zero parent. If the parent vanishes modulo p^k, the divided child modulo p is of the form C_D + alpha^(pD) H_b(alpha), where C_D is independent of b and H_b(alpha)=sum_{i=1}^b alpha^i/i. Zero children lie in one fiber of H_b.

For the finite ring certificates one can take O=Z_p[X]/g_tilde(X), with any monic integral lift of the irreducible residue polynomial g. This is unramified since g is irreducible and separable. If x is the residue class of X in O, the Teichmueller lift of alpha=x mod p satisfies

    z = x^(p^(d(k-1))) mod p^k

for nonzero alpha: write x=z u with u in 1+pO and apply the binomial theorem. This formula uses p^d-Frobenius powers, not p alone, and works for any lift of g. The script checks z^(p^d)=z and its residue at every precision used.

## 3. New degree-sensitive collision bound

Let alpha in F_(p^d)^* have degree d over F_p. For 1<=t<p consider pairs b,b+t in [0,p-1] with H_(b+t)(alpha)=H_b(alpha). After division by alpha^b and clearing the nonzero denominators b+1,...,b+t, this is equivalent to P_t(b)=0, where

    P_t(B)=sum_{j=1}^t alpha^j prod_{1<=i<=t, i!=j}(B+i).

This polynomial has degree <=t-1 with coefficients in F_(p^d). At B=-j, its value is a nonzero F_p multiple of alpha^j. The F_p-span of these t values has dimension min(t,d), since alpha is nonzero and its minimal polynomial has degree d. Consequently the F_p-span of the coefficients has dimension at least min(t,d). In a fixed F_p-basis of F_(p^d), the component polynomials of P_t span a space of dimension at least min(t,d) (row rank equals column rank of the coefficient matrix).

If there are r distinct b in F_p with P_t(b)=0, all component polynomials are divisible by the common monic polynomial prod(B-b). The space of polynomials of degree <=t-1 divisible by this polynomial has dimension at most t-r. Thus

    # {b: 0<=b<p-t, H_(b+t)(alpha)=H_b(alpha)} <= max(0,t-d).

This sharpens #165's t-1. In particular gaps <=d cannot occur within a fiber. If its elements are ordered, for any H in [1,p-1], at most sum_{t=1}^H max(0,t-d) consecutive gaps are short, and at most floor((p-1)/(H+1)) are long. Therefore each fiber has size at most

    B(p,d)=min(1+floor((p-1)/(d+1)),
        min_{1<=H<p}(1+sum_{t=1}^H max(0,t-d)+floor((p-1)/(H+1)))).

In particular B(p,d)<p. A singular factor has at most B(p,d)^(k-1) zero leading k-digit prefixes in its band. This yields effective control for all nonlinear and linear factors, even when deeper cancellations occur. It does not assert that any fixed set of primes covers all n.

For fixed p,m and a residue progression of square roots s with p not dividing s and fixed activation (N|s^2), each zero prefix corresponds to a square-root interval of length <=p^(e/2-k+1)/(2 sqrt(m)). Dividing by the length of the entire square-root band, and letting e grow at fixed k, the omitted relative measure for a factor is at most

    (B(p,d)/p)^(k-1)/(2 sqrt(m)(sqrt(m+1)-sqrt(m))).

For finitely many factors sum these bounds. This gives effective limiting parity proportions for each fixed residue progression by enumerating all prefixes whose activated odd-degree factors have exited, without an independence assumption. Progressions are taken modulo 2p times a common multiple of all root orders, so activation is fixed; elementary progression counting gives the limiting interval weights. The same method extends to full local squareclasses if the complementary unit resultant is included and the divided residues are normed, but the finite audit here only certifies valuations.

## 4. Finite certificates and consequences

The script factors H_m in F_p[X], verifies factor products and Rabin irreducibility, determines exact odd orders (recursive Lucas primality checks on order factors), and evaluates every second digit modulo p^2 for all odd-degree odd-order nonidentity factors in the listed bands. Entries below are (degree, exact order); every nonlinear entry has valuation exactly one for each of the p second digits, independent of e>=2. The script also reports linear zero children.

|p|m|nonlinear odd-degree odd-order factors (degree, order)|
|--:|--:|--|
|43|6|(3,13251)|
|43|16|(3,39753)|
|43|22|(3,5679)|
|11|6|(5,80525)|
|11|7|(3,665)|
|23|7|(3,6083)|
|23|9|(5,3218171)|
|23|12,14|(3,6083) in each|
|23|17|(3,6083), (5,3218171)|
|29|4|(3,6097)|
|29|6,9|(3,871) in each|
|29|22|two (3,6097)|
|31|10|(3,993)|
|31|11|(5,190861)|
|31|13|two (3,14895)|
|31|19|(3,14895)|
|31|22|(5,4771525)|
|31|27|(3,1655), (3,14895), (19,10835331109985198097357138735)|

The three #199 cubic obligations are discharged at candidate level. More explicitly, at p=43, m=6 or 16, the only other activated odd-degree orbit can be the linear factor of order 21, itself valuation one. Thus the parity is [21|n]+[13251|n] or [21|n]+[39753|n] respectively, mod 2. For m=22 the cubic gives [5679|n], while the linear root of order 7 contributes [7|n] when the second digit is not 3. For second digit 3 its deeper linear tree from #199 is still needed; if 7 does not divide n it is irrelevant. In particular m=22, 5679|n and 7 not dividing n is an unconditional odd-valuation family under p not dividing n. When both active orbits have valuation one, their parity cancels: no claim of a nonsquare unit in that case.

For p,m=(11,6),(23,9),(31,10),(29,4) there is precisely one eligible odd-degree nonidentity factor. Therefore every odd square degree satisfying the band, p not dividing n, and the corresponding exact order divisibility has odd discriminant valuation. There are infinitely many such degrees in the hard dyadic quarter: each band has ratio (m+1)/m <7/6 for m>=7, and even for m=4,6 one can choose a fixed positive-length subinterval lying within a hard quarter for infinitely many e, by density of e log_2(p) mod 1. Its square-root interval has unbounded length, so a fixed root progression imposing N|s^2 and p not dividing s meets it. For (43,22), additionally exclude 7|s, possible since gcd(5679,7)=1. No independence of logarithms is required.

Five exact hard-quarter examples, where Q is the largest power of two <=n and 6Q<=4n<7Q:

|p|m|e|s|n=s^2|odd orbit contribution|
|--:|--:|--:|--:|--:|--:|
|11|6|11|1336715|1786806991225|5|
|23|9|12|466634795|217748031904692025|5|
|43|22|10|689534715|475458123190131225|3|
|31|10|12|2806534767|7876637398379744289|3|
|29|4|9|7627347|58176422258409|3|

These are examples of the new certificate, not asserted to be new degree coverage versus all existing PRs.

## Verification, limitations, handoff

Local Python 3.13.5 / SymPy 1.14.0: PASS, 20 bands, 34 odd-degree odd-order orbits of which 25 are nonlinear, 990 second-digit tests, 73 direct full coefficient-sum comparisons modulo p^2 (with Frobenius correction), 956 degree-sensitive collision bounds, 34 recursive Lucas primality certificates, five hard-quarter examples. Measured 6.00 s / 131212 KiB. The committed script replaces dynamic imports of math.prod with a direct import; the exact fresh checkout was not run. The direct sums are checks of the prefix identity, not full discriminant computations. The resultant parity follows from the proof above. No claim of universal depth-two exit.

Lean/lake/elan absent; git ls-remote failed DNS. Lean, cache, repository tests, and verifier NOT RUN. First formal goals: rank of the component coefficient matrix from evaluations at -j; then common divisor dimension bound, prefix Frobenius congruence in an unramified local ring, and exact factor/lift certificates. Replay:

    python3 Yamamura/Research/check_nonlinear_orbit_prefixes.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The main mathematical obstruction remains pointwise existence of an admissible nonsquare witness for every odd square, including local-square survivors and ramified p. This work closes identified local nonlinear obligations, not the target conjecture, and makes no formal or linked graph claim.
