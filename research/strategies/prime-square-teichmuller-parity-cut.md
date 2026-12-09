# Prime-square Teichmüller parity cut for actual cyclotomic norms

Refs #1 (target/exploration; scope comment #7544314163), #69/#167/#231/#235/#239/#251/#253/#255/#256/#260/#276/#283/#284 and concurrent #289–#291. Primary role: mathematical research. No complete proof, formal promotion or new finite-degree frontier claimed. The main branch graph remains in exploration. The support restriction itself follows already from #231/#251/#253; the delta is the aggregate order-q character obstruction on the *squarefree kernel of the actual lower norm alone*, with an elementary prime-square interpolation proof of the support restriction and a normalization identity.

## 1. Notation and exact result

Let q be any odd prime, n=q², L=lcm(1,...,n), A=L F_n, R=Res(Phi_q,A), S=Res(Phi_(q²),A). These are positive odd integers (unit-circle nonvanishing and conjugation, #151; reduction at 2 is a monomial). The normalized discriminant identity is disc(F_n)=n L^(1-n) R S. Write R=K T² and S=K' U² with positive squarefree integers K,K' and positive integers T,U. No auxiliary value Phi_(2d)(2) is substituted for these norms.

For a unit a modulo q, write Q_q(a)=(a^(q-1)-1)/q mod q, the Fermat quotient, and let h be the odd part of q-1.

**Theorem (lower-only obstruction).** For every odd prime q,
    
    (K')^h = 1 mod q².
    
Consequently, each of the following sufficient conditions implies disc(F_(q²)) is nonsquare:
    
    (i) Q_q(K) != 0;
    (ii) there exists a prime p|R with odd v_p(R) and Q_q(p) != 0;
    (iii) Q_q(L/q²)+2 Q_q(T) != 0.
    
Conditions (i) and (iii) are equivalent. In particular, under the square hypothesis both K and K' must belong to the odd-order subgroup of (Z/q²Z)^*. This is a genuine lower-factor-only test: computing S or a quadratic character in the second band is unnecessary, and there is no GRH assumption or conductor-size threshold. The implication (ii) can be strictly stronger than (i), since Fermat quotients can sum to zero. The result does NOT assert that any condition holds for every hard-quarter q; the universal assertion remains open.

## 2. Exclusion of nontrivial relative Frobenius

First q divides neither R nor S: with C=L/q², A mod q = C X^(q²), since only denominator q² has valuation two. Similarly 2 divides neither norm.

Let p be an odd prime distinct from q. Put B=ord_q(p). If p^B != 1 mod q², then ord_(q²)(p)=qB by the binomial theorem (or LTE); in particular it is >=q. We prove p does not divide S.

For p<=n, let p^e<=n<p^(e+1), m=floor(n/p^e). The reduction of A modulo p is a nonzero scalar times H_m(X)^(p^e), where H_m=sum_(j=1)^m X^j/j and m<p. If p<q then m<q; if p>q then m<=n/p<q. A primitive q²-th root has minimal polynomial degree qB>=q, so it cannot be a zero of H_m. The monic resultant criterion excludes p|S.

For p>n suppose p|S. Choose a primitive q²-th root z with F_n(z)=0 in an algebraic closure of F_p. Set y=z^q; y has order q and degree B. The relative degree of z over F_p(y) is q, so its minimal polynomial over that field is X^q-y. All q roots of X^q-y are zeros of F_n. On grouping F_n by exponent modulo q, its remainder modulo X^q-y has, for r=1,...,q-1, coefficient

    b_r = sum_(j=0)^(q-1) y^j/(qj+r).

All these b_r vanish. Consider the numerator

    N(W) = sum_(j=0)^(q-1) y^j prod_(0<=i<q, i!=j)(W+qi).

Its leading coefficient is sum_j y^j=0, hence degree <=q-2. But N(r)=0 for each r=1,...,q-1, since all qj+r are units and b_r=0. The q-1 distinct zeros force N=0. This is impossible: N(-qj)=y^j prod_(i!=j) q(i-j) is nonzero. Thus p does not divide S.

This elementary interpolation is the q² endpoint of the full-fiber budget #251/#253 and not an improvement of their general bounds. It directly excludes the entire nontrivial relative Frobenius case for the prime-square tower.

## 3. Aggregate parity and explicit q-adic normalization

For p distinct from q, the norm valuation v_p(S) is a multiple of f=ord_(q²)(p), the common residue degree in Q(zeta_(q²)); this is the ordinary ideal-norm formula. If v_p(S) is odd, then f is odd. By section 2, f=B and B|h. Therefore every prime occurring in K' satisfies p^h=1 mod q². Multiplication proves the theorem's first assertion. Likewise v_p(R) is a multiple of ord_q(p), so every prime occurring in K satisfies p^h=1 mod q, even when it does not lift. Thus the obstruction is specifically a mod-q² lift, not the mod-q quadratic-character filter of #260/#264. If disc is square, positivity forces K=K', hence K^h=1 mod q² and Q_q(K)=0. For (ii), section 2 directly forces v_p(S)=0, hence odd total valuation. Additivity of Fermat quotients modulo q also proves that (i) implies (ii).

The normalization identity is

    R = C^(q-1) mod q²,   C=L/q².

Indeed in the localization of the cyclotomic integer ring at q, the term with denominator q² in q² F_n(zeta_q) is 1, terms with denominators qj for 1<=j<q sum to q sum_j 1/j, and every remaining term is in q² times the localized integer ring. Since sum_j 1/j=0 mod q (inversion permutes nonzero residues and their sum vanishes), q² F_n(zeta_q)=1 mod q². Take the product of all q-1 conjugates and multiply by C^(q-1). The congruence descends to the rational integer ring localized at q. Taking Fermat quotients gives

    Q_q(K)+2Q_q(T)=Q_q(R)=(q-1)Q_q(C)=-Q_q(C) mod q.

This proves equivalence with (iii). The q-adic discriminant itself remains locally square; the obstruction instead forces a different rational prime of odd total valuation. In particular, there is no conflict with local squareness at the degree prime.

One further exact support restriction: for p<=n with odd v_p(S), m>=B by the leading-band root-degree bound. Since p<=q² and p odd, B=1 would force p=1 mod q², impossible. Thus B>=3 and p<=n/3. If p>n and B=1, then p>=2q²+1. These exclude upper odd support in the entire first/second exponent-one bands, but do not establish a lower odd valuation in those bands.

## 4. Controls and the remaining gap

At hard q=5, the exact integer norm is
    R=11 * 31² * 751 * 24050371891816688236678350611883781.
All primes in this factorization have deterministic Lucas certificates (or trial division) in the checker. K^4=11 mod 25, Q_5(K)=2. This verifies the aggregate criterion, while (K/5)=+1. At q=5,7,29, respectively p=11,88725463,9281 have v_p(R)=1 and nonzero Q_q(p); the exact norm computation uses only multiplication by A in Z[X]/Phi_q. These are alternative certificates for degrees already covered by previous work (e.g. #239/#250); no new degree frontier claimed. The abstract pair p=11,41 at q=5 has nonzero individual Fermat quotients summing to zero, illustrating the limitation of the aggregate filter, not an actual collision counterexample.

#235 offers exact complementary support saturation; the present test avoids the degree-(q²-q) complementary resultant and does not need its modular gcd. It does require the squarefree kernel or a known odd valuation of the lower norm. #255's split-prime abstract model remains compatible (split primes modulo q² have zero Fermat quotient); #256's collision example has two different conductors at a composite root parameter and is not contradicted. #276/#283's ~5.346 GRH constant gap is bypassed *for inputs satisfying the new sufficient criterion*, not closed uniformly. #284/#290's auxiliary rank and transfer bounds do not imply this criterion for q. #289–#291 do not provide pointwise prime-square coverage. The proof does not exclude cancellation among lifting primes, nor show that Q_q(K) is nonzero for any previously uncovered q. In particular the statement "all odd valuations of R are supported on lifting primes" has not been disproved uniformly. An order-q character of a squarefree kernel is not a character on rational squareclasses without choosing the canonical squarefree integer representative: the quotient Q_q(R) itself cannot replace Q_q(K), since square factors can have nonzero Fermat quotient.

The first unresolved mathematical obligation is to prove an actual nonlifting odd valuation (or a different global witness) for every remaining hard q. One concrete new sufficient sub-obligation is Q_q(T) != -Q_q(C)/2 mod q; it is not established by the normalization congruence. This is a conditional coverage theorem with a lower-only arithmetic hypothesis, not a solution of the universal problem.

## 5. Verification and handoff

Hosted V8 replay of the exact BigInt checker passed: three private valuation controls, a Lucas-certified full lower factorization and aggregate obstruction, eight q-adic normalization congruences, one aggregate-cancellation control. The mathematical argument is a prose candidate; tests do not verify the universal theorem. Lean 4.36.0 now contains `Yamamura.Research.PrimeSquareTeichmullerParity`: kernel-reduced exact kernel odd-order/Fermat quotient obstruction, three private-control Fermat quotient digits, aggregate cancellation control, and modulus separation. The prime-square interpolation support proof, norm valuation divisibility, Fermat quotient multiplicativity, normalization identity, and squarefree-kernel logical synthesis remain unformalized. Local verification: PASS exact BigInt V8 replay (3 private valuation controls, Lucas-certified aggregate example, 8 normalization congruences, one cancellation control); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No graph/route/status promotion or Target/Result/verification changes. First formal goal: show the numerator has degree <=q-2 and q-1 distinct zeros, then prove norm valuation divisibility, Fermat quotient multiplicativity, and the normalization identity. Next commands:

    node Yamamura/Research/check_prime_square_teichmuller.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean quotient input

`Yamamura.Research.FermatQuotientInput` kernel-checks the local algebraic core of Fermat-quotient arithmetic: `(q)² = 0` in `ZMod q²`, the exact addition rule `(1+qu)(1+qv) = 1+q(u+v)` (the core of `Q_q(ab) ≡ Q_q(a)+Q_q(b)`), and the doubling rule `(1+qu)² = 1+q(2u)` (the core of `Q_q(a²) ≡ 2Q_q(a)`), plus the odd-part sign input. The numerator degree/root contradiction, norm valuation identities, and the full normalization `R=(L/q²)^(q-1)` remain unformalized.
