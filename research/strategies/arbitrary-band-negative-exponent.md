# Arbitrary-band inverse-exponent witnesses and explicit higher-band towers

Refs #1 (target, exploration), #151, #202 (general band compression), #211 (third-band inverse exponent), #172 (even-power transfer). Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541753366. Primary role: mathematical research. Target, graph, and active route unchanged. Lean verification NOT RUN.

## Exact candidate theorem

Let n>1, n=1 mod 4; p odd prime; q=p^e, e>=1; m=floor(n/q) with 1<=m<p. Write H_m(X)=sum_{j=1}^m X^j/j in F_p[X], G_n=(X^n-1)/(X-1), and h=m H_m/X, a monic polynomial. Let alpha range over all roots of h in the algebraic closure, with multiplicities, and L be the lcm of their multiplicative orders (empty lcm 1). They are nonzero, since h(0)=m. Assume n=-1 mod L.

Let D_n=disc(F_n). Then:
* If H_m(1)!=0, its exact square class in Q_p is [n*m], **including when p divides n**.
* If H_m(1)=0 and p does not divide n, its exact square class is [-m].
* If H_m(1)=0 and p divides n, the normalized resultant is singular; neither formula is asserted.

Proof. q F_n is p-integral and reduces to H_m(X)^q by Frobenius, since only indices divisible by q have nonzero scaled coefficients. The monic derivative G_n has degree n-1 and D_n=n q^(-(n-1)) Res(G_n,q F_n). The sign is positive because n=1 mod4. Since n-1 is even, the factor q^(-(n-1)) is a rational square. Reduction commutes with the resultant, and the monic-root formula with multiplicities (no separability hypothesis on G_n or h) gives

    R = Res(G_n,qF_n) mod p
      = m^(-q(n-1)) (product_alpha G_n(alpha))^q.

The zero root of H_m contributes G_n(0)=1. At alpha !=1, the hypothesis gives G_n(alpha)=(alpha^(-1)-1)/(alpha-1)=-alpha^(-1). By Vieta, product_alpha alpha=(-1)^(m-1)*m. Thus if 1 is not a root, the product is exactly 1/m. If 1 is a root, it is simple: H_m'(1)=m!=0 mod p. Its actual contribution G_n(1)=n replaces the formal contribution -1, so the product is -n/m. Therefore in the first case R is a p-adic unit of squareclass [m]; in the second case with p not dividing n, R is a unit of squareclass [-n*m]. An odd-prime unit with square residue is a square in Q_p by Hensel, and the extra factor n gives the two asserted squareclasses. The exponent q is odd. The third case is genuinely singular at this order.

For n=s^2 odd, the condition n=-1 mod L is solvable in s iff v2(L)<=1 and each odd prime divisor of L is 1 mod4 (CRT and lifting of the simple roots of X^2+1). If p=1 mod4, each alpha then has order with 2-part at most 2, hence is a square in its own finite residue field. All factor norms are squares, as is -1, so neither nonsingular case yields a witness in this inverse-exponent route. If p=3 mod4, a factor of even degree contributes a square to the product of G_n(alpha): in its residue field both -1 and alpha are squares. For an irreducible factor of odd degree with root alpha!=1, the norm of -alpha^(-1) is nonsquare exactly when ord(alpha) is odd. This follows from cyclicity of finite fields, v2(p^f-1)=1 for odd f, and the equality of the quadratic characters of an element and its norm. Count these factors with multiplicities; the root 1, if present and p does not divide n, contributes n=s^2 and does not count. Thus the parity of this factor count is an exact character test. In particular, it is not necessary that h split, nor that its roots be simple.

## Even-power propagation and explicit higher-band families

Suppose H_m(1)!=0 and a base odd square N=t^2 in band m has the above inverse-exponent condition and (m/p)=-1. Set n_a=N*p^(2a), e_a=e+2a for any integer a>=0. Band m is unchanged. Although n_a may no longer be -1 mod L, the Frobenius permutation alpha -> alpha^(p^(2a)) of the multiset of roots of h implies

    product_alpha (alpha^n_a-1)/(alpha-1)
      = product_alpha (alpha^N-1)/(alpha-1) = 1/m.

No root is 1, so the denominators are invertible. The same resultant argument proves [D_(n_a)]=[m] in Q_p for every a>=0, including all a>=1 where p divides n_a. This is an application of the even-power transfer mechanism in #172, not a claim of novelty for that mechanism itself.

Four explicit base certificates (m,p,e,t,L; factor degrees of h):
* (6,11,10,415743,80525; 5).
* (7,347,2,945,346; 1,1,1,1,1,1).
* (5,587,2,1327,586; 1,1,1,1).
* (5,1283,2,3051,1282; 1,1,1,1).

Each h divides X^L-1 over F_p, h(1)!=0, t^2=-1 mod L, and m is a nonsquare mod p. The first example is nonsplit: the monic h in ascending coefficients is (6,3,2,7,10,1) over F_11, irreducible of degree five; L=80525=5^2*3221. The other examples split. The four families are thus unconditional discriminant nonsquareness candidates by the preceding elementary argument. Their base degrees are 172842242049, 893025, 1760929, and 9308601 respectively.

Every such tower intersects the hard dyadic quarter infinitely often, since log_2(p) is irrational (otherwise powers of the distinct primes 2 and p would be equal). The fractional parts of log_2(N)+2a log_2(p) are dense and recurrent in the interval (log_2(3/2),log_2(7/4)). This remains true after restricting a to any infinite arithmetic progression; in particular a multiple of the multiplicative order of p^2 modulo 2^B for any fixed B. Hence these towers also intersect the hard quarter infinitely often while preserving the base's residue modulo 2^B.

For the root-one correction, m=3, p=11, n=4489=67^2, e=3 is a separate concrete check. The two roots are 1 and 3 (order 5), n=-1 mod 5, 3*11^3<=n<4*11^3. The product is -n/3=7 mod11, a nonsquare, although 3 is a square mod11. This example verifies the change of sign, not a new classification of the already studied 11-adic cases.

## Reproducibility and next goal

The exact script Yamamura/Research/check_arbitrary_band_negative_exponent.py uses binary modular geometric sums in F_p[X]/(h), independently evaluates Res(h,G_n mod h), tests primality, factor degrees, divisibility by X^L-1, root congruences, the band inequalities and Euler's criterion. Local Python 3 / SymPy 1.14.0 replay passed all 32 tower checks (a=0..7 for each of the four rows) plus one root-one case. Finite checks are not the proof of the infinite towers: the Frobenius permutation identity is. The four rows were discovered in a finite split-prime scan p<10000 and nonsplit scan p<1000; these discovery scans are not a complete classification and no claim relies on their exhaustiveness.

Lean/lake/elan unavailable in this environment. The small algebraic Lean candidate ArbitraryBandNegativeExponent.lean is uncompiled. First unresolved formal goal: check the negative-exponent geometric identity and incorporate it into #202's general-band resultant bridge; then formalize the multiplicity and root-one correction, and verify the four finite-field certificates. Next commands: lake exe cache get; lake env lean Yamamura/Research/ArbitraryBandNegativeExponent.lean; python3 Yamamura/Research/check_arbitrary_band_negative_exponent.py; python3 -m unittest discover -s tests; python3 scripts/verify.py.

Remaining mathematical obstacle: no pointwise existence theorem for an admissible (m,p,e) for every odd square. In particular, the inverse-exponent condition is restrictive: fixed finite collections of order moduli cannot force n=-1 for every square (choose s=1 modulo all odd parts, excluding any modulus with a nontrivial odd part). This obstruction does not rule out other residues or bands, and the four towers are not evidence of universal coverage. No proof of the target, graph formal declaration, or route selection is claimed.
