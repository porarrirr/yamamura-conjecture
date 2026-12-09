# 31-adic odd-orbit certificates and the paired cubic squareclass

Refs #1 (target, exploration), #2, #11, #21, #38, #97. Mathematical research candidate, distinct from concurrent p=29 and near-fourth-band work. No target, proof graph or active-route changes.

## Exact statements

Write p=31, G_n=1+X+...+X^(n-1), H_b=sum_{k=1}^b X^k/k, F_n=1+H_n. Let n be odd, p not divide n, and e>=2 with p^e<=n<p^(e+1). Write its leading base-p digits as b,r,s,j (s exists for e>=2; j for e>=3), so b=floor(n/p^e), r=floor(n/p^(e-1)) mod p, s=floor(n/p^(e-2)) mod p. Set A=p^e F_n, R=Res(G_n,A). The discriminant has valuation v_p(D_n)=v_p(R)-e(n-1).

The following are sufficient conditions for odd v_p(D_n), hence nonsquareness:

| b | Additional divisibility | Exact v_p(R) |
|---:|---|---:|
| 4,6,7 | 15 divides n | 1 |
| 10 | 993 divides n | 3 |
| 19 | 14895 divides n | 3 |
| 21 | 5 divides n, r != 9 | 1 |
| 21 | 5 divides n, e>=3, r=9, s in {6,25}, j outside the exceptional list below | 3 |

For band 21 and 5|n, r=9, the valuation of R is exactly 2 for all s if e=2, and for all s outside {6,25} if e>=3. In the deeper cells (e>=3, r=9, s=6 or 25), v_p(R)=3 except the following fourth digits, at which v_p(R)>=4 (not an assertion of nonsquareness there):

| e | s | j with v_p(R)>=4 |
|---|---:|---|
| 3 | 6 | 1,23,29 |
| 3 | 25 | 30 |
| >=4 | 6 | 2,22 |
| >=4 | 25 | 1,23,29 |

For band 13 and 14895|n, v_p(R)=6 for every r. This is not an odd-valuation certificate. Below we resolve the unit character exactly for odd square degrees in this band: among the 1064 attainable square residue classes n mod 461760 with 14895|n, exactly 532 yield a nonsquare unit for each specified second digit r (in combination with the computed singular character). Each such pair of residue class and second digit occurs for infinitely many odd squares with p not dividing n. Thus the double cubic cancellation is not itself a squareclass obstruction.

All statements concern the local discriminant, and imply the relevant Yamamura instances only using the published irreducibility and alternating-group containment, not yet linked in Lean. The squareclass criterion does not assert pointwise coverage of arbitrary degrees.

## Proof: singular root valuations

The derivative identity F_n'=G_n yields D_n=(-1)^(n(n-1)/2) n Res(G_n,F_n). Because n is odd and p does not divide n, the factor p^(-e(n-1)) is a square and the valuation of D_n has the parity of v_p(R). All n-th roots of unity belong to an unramified extension of Q_p. Their reductions are distinct; G_n excludes 1. By the monic root product formula, v_p(R) equals the sum of the individual integer valuations at the nonidentity n-th roots.

The coefficient of X^k in A has valuation e-v_p(k). Therefore modulo p the reduction is H_b(X^(p^e)). Frobenius permutes the nonidentity n-th roots, so singular orbits are precisely the irreducible factors of H_b with root order h>1 dividing n. Since n is odd, even-order factors never contribute. For e>=2, write y=z^(p^(e-2)) for a nonidentity root z. This substitution permutes the roots and preserves orbit. Then modulo p^3,

    A(z) = H_b(y^(p^2))
         + p sum_{1<=k<=bp+r, p not dividing k} y^(pk)/k
         + p^2 sum_{1<=k<=bp^2+rp+s, p not dividing k} y^k/k
         + [e=2] p^2.

All omitted coefficients have valuation >=3. In particular, modulo p^2 the first two terms suffice. For e>=3, use y=z^(p^(e-3)) instead; the analogous expression modulo p^4 is

    H_b(y^(p^3))
    + p sum_{k<=bp+r, p not dividing k} y^(p^2 k)/k
    + p^2 sum_{k<=bp^2+rp+s, p not dividing k} y^(pk)/k
    + p^3 sum_{k<=bp^3+rp^2+sp+j, p not dividing k} y^k/k
    + [e=3] p^3.

The bounds follow directly by writing k=p^(e-i)u with p not dividing u and using floor(n/p^(e-i)). There is no dependence on omitted lower digits at the stated precision.

Here are all nonidentity odd-order irreducible factors, listed monic in F_31[X]. The replay factors H_b, checks irreducibility and product, and tests the odd part of 31^d-1 at each irreducible residue root, then its exact order by division by each prime divisor.

| b | f | d | order h |
|---|---|---:|---:|
|4|X-10|1|15|
|6|X-14|1|15|
|7|X-7|1|15|
|10|X^3-10X^2-8X-1|3|993|
|13|X^3+9X^2-4X+13|3|14895|
|13|X^3-2X^2-X-10|3|14895|
|19|X^3-8X^2+7X+12|3|14895|
|21|X-4|1|5|

For a factor f of degree d, use the monic integral lift f* to form B=(Z/p^k)[X]/f*. This is the quotient modulo p^k of the ring of integers of an unramified extension: the residue polynomial is irreducible and separable, and the monic lift gives the unramified extension. If x is the residue of X in B, t=x^(p^((k-1)d)) is the unique lift of the residue root having exact order h. Indeed x^h=1 mod p, so raising to p^((k-1)d) kills the principal-unit part mod p^k (binomial expansion), and t mod p=x mod p since p^d acts trivially. Uniqueness also follows from the unit derivative h t^(h-1). Hence evaluating the displayed formula at t is exact in this finite ring. The quotient is represented by d integer coefficients reduced mod p^k, so valuation >=a is equivalent to all those coefficients being 0 mod p^a.

The script checks every second digit for all eight factors (248 cells). Every valuation is exactly 1 except b=21,r=9, where the unique root has valuation >=2. The third- and fourth-digit tables follow from the displayed formulas and exact finite-ring sums. Conjugate roots in one orbit share valuation since the normalized valuation is Galois invariant. Summing over the d roots proves the assertions, including the paired cubic v_p(R)=6 in band 13.

## Resolve the unit character in the paired cubic band

Suppose b=13, 14895|n, n odd and p not dividing n. Denote the two cubic factors by f_1,f_2, and let C=f_1*f_2 in F_31[X]. The remaining factorization of H_13 is

    H_13 = 12 X (X^2-15X+11) C (X^4-9X^3-13X^2-8X-11).

The quadratic and quartic have orders 960 and 115440, both even. The nonsingular root product modulo p equals Res(G_n/C,H_13), because Frobenius permutes the noncommon roots. This uses G_n reduced modulo p and C divides it, with simple roots. Since deg(G_n/C)=n-7 is even, swapping the resultant arguments contributes no sign, and the leading coefficient 12^(n-7) is a square. At a root a of a noncommon nonzero factor, G_n/C evaluates to (a^n-1)/((a-1)C(a)). At zero it equals 1/C(0). At a root a of C, it evaluates to G_n'(a)/C'(a)=n/(a(a-1)C'(a)). The n factors from the two cubics contribute n^6, a square. All denominators are nonzero, since G_n is separable and all the displayed factors are distinct. For a quadratic character, inversion leaves the character unchanged. Consequently the character of the nonsingular root product is

    K chi_2(a_2^n-1) chi_4(a_4^n-1),

where a_2,a_4 are residue roots of the quadratic and quartic, chi_d(u)=u^((31^d-1)/2) in F_(31^d), identified with +/-1. The norm character over F_31 equals chi_d by the norm exponent. K is the product of the denominator characters and chi(C(0)); the replay computes K=-1.

The singular contribution after division by p^6 has character S_r, the product of the two cubic characters of A(z)/p. It is computed mod p^2 using the equivalent change y=z^(p^(e-1)), namely

    U_r(y) = (H_13(y^p) + p sum_{k<=13p+r, p not dividing k} y^k/k)/p mod p.

The division is legitimate at each cubic root and the quotient is nonzero by the first table. Evaluating at y rather than z merely permutes each Frobenius orbit. The list S_0,...,S_30 is

    [-1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1,1,1].

Thus for an odd square n, the normalized unit of D_n has character

    -S_r chi_2(a_2^n-1) chi_4(a_4^n-1).

Indeed n and p^(-e(n-1)) have square class 1 and the discriminant sign is +1. For general n=1 mod4 with the same hypotheses an extra Legendre factor (n/31) is needed.

An odd square divisible by 14895=3^2*5*331 is exactly n=(4965*t)^2 with t odd. The complementary character depends only on n modulo L=lcm(960,115440)=461760. Exhaust the residues with t odd in a complete period L/gcd(L,4965^2)=30784. There are exactly 1064 distinct n residues: 532 with complementary character +1 and 532 with -1. Every r therefore certifies exactly 532 of these residue classes. For example n=385175390625=(4965*125)^2 lies in the band, with r=30 and normalized unit character -1. The nearby squares (4965*121)^2 and (4965*123)^2 have character +1 here, so no claim that the band is universally certified.

Infinitude: fix any represented residue by selecting an odd t congruence class modulo 30784, then refine by CRT modulo 31 to avoid 31|t. For fixed r and arbitrarily large e, t lies in

    [ sqrt((13+r/31)*31^e)/4965,
      sqrt((13+(r+1)/31)*31^e)/4965 ).

Its length tends to infinity. It eventually contains a member of the selected congruence class, so every combination of residue and second digit is realized by infinitely many admissible squares. This is not a density or coverage claim beyond those cells.

## Reproducibility and limits

Replay from repository root:

    python3 Yamamura/Research/check_p31_orbits.py

Local execution used Python 3.13.5 / SymPy 1.14.0, 4.83 s, peak RSS 158708 KiB. Eight irreducible odd-order factors, 248 second-digit cells, 62 third-digit entries and 124 fourth-digit entries checked; 1064 complementary square residues; 248 independent sparse original-coefficient controls at e=5 (one admissible degree per orbit and second digit, not a scan of all degrees). The controls compute normalized original coefficients by stripping powers of 31 rather than by the separated harmonic sums. The factorization and finite-ring checks are exact, not probabilistic. They are not Lean kernel certificates.

Lean/lake unavailable in the local environment. Cache, standard tests and verifier NOT RUN. First formal obligation: coefficient-layer expansion mod p^k, for p not dividing n and e>=k-1; then unramified root lifting and the resultant valuation sum. Next:

    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The remaining global obstacle is existence of a nonsquare local witness for every degree. In band 21 the listed fourth-digit cells with valuation >=4 are still unresolved by valuation; in band 13 half the attainable square classes are local squares for each second digit. A genuinely stronger route must address simultaneous local escape, not merely extend the finite list of p-adic bands. No endpoint, formal declaration, graph link or selected-route change claimed.
