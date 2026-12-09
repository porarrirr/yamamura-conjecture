# Square-root offsets in every even-exponent band

Role: mathematical research, target node / exploration. Refs #1 (scope comment 7541945897), #151, #174, #202, #213, #93, #104, #103, #168, #222, #227, #228. Candidate prose proofs; no formal declaration or pointwise existence claim.

## 1. Exact local bridge

Write F_n=1+sum_{i=1}^n X^i/i, G_n=1+...+X^{n-1}, H_m=sum_{i=1}^m X^{i-1}/i. Let n=s² be an odd positive square, p odd, e>=1, q=p^e and m=floor(n/q)<p, m>=1. Since F_n'=G_n and the leading coefficient is 1/n, disc(F_n)=n*p^{-e(n-1)} Res(G_n,p^e F_n) (the sign is positive for n=1 mod 4). Both rational prefactors are squares. The integral p-local polynomial p^e F_n reduces to X^q H_m(X)^q: only indices divisible by q survive. The monic G_n permits evaluation of its resultant even when degree drops, and Res(G_n,X)=1. Thus Res(G_n,p^e F_n) mod p equals Res(G_n,H_m)^q. Since q is odd and H_m has leading coefficient 1/m, the discriminant is a nonsquare in Q_p whenever the following product has Legendre symbol -1:
    
    T = product over roots a of H_m mod p of G_n(a).

Roots are counted with multiplicity; the leading coefficient factor (1/m)^{n-1} is square. This works even for p|s if the residue is nonzero. Zero gives no valuation-parity conclusion. This restates the bridge of #151/#202; the delta below is a compression adapted to square roots, not offsets in n.

## 2. Arbitrary even-exponent bands

For e=2j (j>=1), put Q=p^j, and choose any integer k>=1 and signed integer d with s=kQ+d. For every nonzero root a of H_m in an algebraic closure of F_p, let sigma denote p-Frobenius. Then exactly

    a^n = a^(d²) sigma^j(a)^(2kd) sigma^(2j)(a)^(k²).

This follows by expanding s²; negative exponents are legitimate since H_m(0)=1. For a!=1 use G_n(a)=(a^n-1)/(a-1); for a=1 use G_n(1)=n mod p. Consequently the full normalized residue for any even band is computable from signed root offsets and two Frobenius powers, with repeated roots retained. One may take k nearest to s/Q, so |d|<=Q/2. This statement applies to every degree and every eligible even band, not merely a fixed tower. It does not assert that any given degree admits a negative residue in such a band.

### Prime-independent singularity certificate

Fix m>=2, k>=1, d integer. Put r=m-1, L=lcm(1,...,m), A=L/m, P=L H_m, and let a_1,...,a_r be its complex algebraic roots; theta_i=A a_i are algebraic integers (roots of the monic polynomial A^{r-1} P(T/A)). Define the following rational integer B, with the product taken over ALL ordered triples i,l,t of roots:

* d>=0: product of theta_i^(d²) theta_l^(2kd) theta_t^(k²) - A^((k+d)²).
* d<0, u=2k|d|: product of theta_i^(d²) theta_t^(k²) - A^(d²+k²-u) theta_l^u.

The powers of A are nonnegative. Integrality follows from algebraic integrality and invariance under every Galois permutation of the roots. For p>m, A is a unit. Reduction of all roots in a splitting field at any prime above p is legitimate (and preserves multiplicities). If a nonidentity root is singular, the preceding Frobenius formula yields a zero factor in B mod that prime, hence p|B. The same implication holds for an identity singular root, but it is useful to check the identity separately: it is singular exactly when p|s and H_m(1)=0 mod p. Thus p∤B excludes all singular roots; alternatively one may explicitly check the identity and use B to exclude the others.

Nonzero criterion, uniform in the Galois group. Set b=(m-1) floor(log_2 m). Each root a of H_m has a nonzero 2-adic valuation, with absolute value between 1/(m-1) and floor(log_2 m). Indeed the coefficient valuations -v_2(i) have a unique minimum at the largest power of two <=m, excluding a valuation-zero root by the ultrametric inequality. The other bounds follow from slopes of the Newton polygon, whose horizontal lengths are <=m-1 and whose endpoint heights differ by at most floor(log_2 m). Hence when

    d² > b(2k|d|+k²)

the term d² v_2(a_i) dominates the other two terms of the valuation of a_i^(d²) a_l^(2kd) a_t^(k²); no such product can equal 1. Therefore B!=0. The simpler sufficient condition |d|>=3bk implies the strict inequality.

Cauchy's bound gives |a_i|<=m+1, since the ratios of nonleading coefficients to the leading coefficient are at most m. In both signed cases each integer factor is bounded in absolute value by 2 (A(m+1))^((k+|d|)²). Thus

    log |B| <= r³ [log 2 + (k+|d|)² log(A(m+1))].

Under the nonzero criterion, a prime exceeding the exponential of this explicit bound cannot be singular. This is a square-root-gap bound, independent of p and j for fixed m,k,d. It allows offsets of order sqrt(log p) in the square root (when m,k fixed), rather than requiring n-m*p^e itself to be small. It excludes singularities only; it does not force a negative character. For smaller offsets B may vanish; no exclusion then follows from this construction. B may be computed as a multiplication determinant in the triple tensor quotient by the monic polynomial of theta; the diagonal embedding of the Frobenius orbit is not required.

## 3. Complete third-band even-exponent specialization

For p>13, e=2j, third band, let h=2p^j-s>0 (odd), so n=(2p^j-h)² and 3p^(2j)<=n<4p^(2j). Conversely p^j>4h suffices for band eligibility. The roots a,b of 2X²+3X+6 satisfy ab=3, a+b=-3/2 and (a-1)(b-1)=11/2. Define V_0=2, V_1=-3, V_{t+2}=-3V_{t+1}-12V_t, so V_t=2^t(a^t+b^t). Put

    u=(h-2)², w=(h+2)²
    C_h=(3^u+1)2^u - V_u
    D_h=(3^w+3^(8h))2^w - 3^(4h)V_w.

If j is even or (-39/p)=+1, both a^(p^j)=a and b^(p^j)=b. Then a^n=a^u, b^n=b^u, and exactly

    T=G_n(a)G_n(b)=2^(1-u) C_h/11 mod p.

Otherwise j is odd and Frobenius exchanges the two roots (discriminant -39); then a^n=a^(h²+4)b^(-4h)=3^(-4h)a^w, and similarly for b. Thus

    T=2^(1-w) 3^(-8h) D_h/11 mod p.

All omitted scalar factors are squares after multiplying by 11. In particular the exact local criterion including singular and ramified cases is

    (T/p) = (11 C_h/p)  if j even or (-39/p)=1,
            (11 D_h/p)  otherwise.

This is a unit-character criterion; when the symbol vanishes the actual discriminant valuation is not determined. The identity root is absent because H_3(1)=11/6 and p>13. It works for arbitrary odd square n in this even-exponent third band, including p|s.

Both C_h and D_h are positive integers: their formulas before clearing positive denominators are complex absolute squares, and nonzero also follows from the parity below. V_t is odd for t>=1; mod 8, V_1=5 and V_t=1 for t>=2. For odd h, u,w are 1 mod 8; u=1 exactly for h=1,3. It follows that C_h=11 for h=1,3, and otherwise C_h=7 mod 8; D_h=7 mod 8 always. Thus 11D_h=5 mod 8, and 11C_h=5 mod 8 for h>=5. These are nonsquares in Q, whereas 11C_h=121 for h=1,3. Both constants are odd and nonzero, so there are no singular primes in the respective branch except divisors of the explicit constant. For example h=1 gives D_1=3^8*11*61, hence inert odd-j witness character (61/p).

For fixed odd h, outside the finite bad primes and for p sufficiently large (or j sufficiently large for any fixed p), eligibility holds. The nontrivial positive rational squareclasses of 11C_h and 11D_h cannot equal the negative squareclass -39. Quadratic reciprocity/Dirichlet therefore gives density exactly 1/2 of primes with negative character for each fixed odd j and h>=5 (1/4 for h=1,3); for even j the density is 1/2 if h>=5 and zero otherwise. This is a fixed-offset density statement with variable p; it is NOT pointwise for a specified s. It is included as an arithmetic check of the candidate construction, not as the sought conclusion.

## 4. Selection obstruction and remaining obligations

For a fixed odd root s, the candidates in the preceding third-band construction are prime powers Q=p^j in (s/2,s/sqrt(3)] and h=2Q-s, so the modulus/character constants vary with p. An application of Dirichlet for each fixed h does not guarantee any prime power in this moving interval with the correct h. Nor does the fact that a positive constant is 5 mod 8 imply a negative character at a prime constrained by s. See research/failures/even-third-band-pointwise.md for an exact hard-quarter counterexample to restricting to this band.

The e=1 second-band witnesses from #151/#213 remain complementary; #207/#204/#212/#225 give primitive negative-character factors from n±c and cyclotomic values, but their band eligibility is separate. G_n(1)=n=s² supplies no direct odd valuation. Harmonic identity-root singularity p|s, H_m(1)=0 mod p and nonidentity singularities p|B require genuine higher p-adic valuation analysis; #218 and related PRs address some of these. A zero residue is not itself a nonsquare certificate. The new B bound does not resolve ramified or singular primes when p divides B. #7/#158/#163 rule out fixed finite-prime coverage and #168/#227 show the surviving third dyadic quarter is already square in Q_2. #228's exception upper bound is not an empty exception set. None of these are promoted to a full proof.

First unresolved mathematical goal: for every prescribed odd s with s² in the hard quarter, select (p,e,m) such that the actual resultant unit character is negative, or certify odd valuation at a singular prime. The new compression supplies exact tests for every even e and restricts singular candidates, but the pointwise negative-character selection remains unresolved. A simultaneous estimate for the moving characters, or an independent odd-valuation argument, is needed. No graph/Target/Result changes.

## 5. Replay

    python3 Yamamura/Research/check_square_root_offset.py

Local Python 3.13.5 stdlib replay of the source: 1163 third-band exact finite-field norm comparisons (20 singular, 88 ramified); 362 arbitrary-band exponent comparisons; 39 triple-determinant scope cases (one singular implication); 32 mod-8 checks and the n=1681 obstruction/second-band witness. Runtime about 0.63 seconds. A preliminary linear trace implementation timed out; replaced by exact doubling. Fresh checkout not replayed. The tests do not establish the general nonzero bound or prime density (these are prose arguments). Lean/lake/elan absent; cache, repository tests, verifier NOT RUN. Draft PR only. The square-offset expansion and signed odd-characteristic Frobenius powers are kernel-checked in `Yamamura.Research.SignedFrobeniusExpansion`. First remaining formal goal: quadratic norm identities and the #202 discriminant bridge. Next commands in Lean-equipped checkout: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py.
