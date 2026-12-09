# Norm-one odd Frobenius orbits through leading band nine

Refs #1 (target, exploration), #75 (prior compound-matrix norm-one criterion and bands through seven), #154 (subset products), #205 (power-resultant rank), #113/#116 (ramified orbit parity), #151/#202 (leading-band discriminant reduction). Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541679653. Primary role: mathematical research. Candidate proof, not a formal declaration. New delta: complement and boundary-state compression of the exterior determinant, odd-orbit classification through bands 8 and 9 with certified prime factors, and explicit ramified transfer under gcd(n,p-1)=1. No claim that the underlying norm-one observation is new.

## Exact claim

Let p be an odd prime, n odd, gcd(n,p-1)=1, p>m, 2<=m<=9, and let H_m(X)=sum_{j=1}^m X^j/j over F_p. Write n=p^a u with p not dividing u. For every nonidentity u-th root z with H_m(z)=0 whose residue degree f is odd, the tuple (m,p,f,ord(z)) is one of

| m | p | f | order |
|---:|---:|---:|---:|
| 6 | 29 | 3 | 871 |
| 7 | 43 | 5 | 3500201 |
| 8 | 1666211 | 3 | 2776260762733 |
| 9 | 29 | 3 | 871 |
| 9 | 356749 | 5 | 16197659868255972161501 |

Conversely each listed tuple occurs precisely when its order divides u, subject to the displayed hypotheses (there is a root of that exact order). This is a classification of **odd-degree nonidentity** singular factors; even-degree factors and the identity root are not excluded.

For n=q^2 with q an odd prime, p not dividing n, gcd(n,p-1)=1, p^e<=n<p^(e+1), m=floor(n/p^e) between 2 and 9, no such odd-degree factor exists. All listed orders except 3500201 have at least two distinct prime divisors. The remaining prime order would force q=3500201, p=43, but 43^8=11688200277601 and q^2=12251407040401 have leading digit 1, not 7. Thus this extends the odd-orbit portion of #75, not its stronger all-orbit conclusion in the smaller bands.

## Proof of norm-one certificate

Let d=m-1 and P(X)=m H_m(X)/X, a monic polynomial of degree d over Z localized at the primes at most m. Its constant term is m. For a nonidentity root z of degree f, its norm z^(1+p+...+p^(f-1)) lies in F_p^* and has order dividing u. Since gcd(u,p-1)=1, this norm is 1. Its monic minimal polynomial therefore has constant term (-1)^f. Degree one is impossible. The product of all d roots of P, counted with multiplicity, is T=(-1)^d m.

Let C be the companion in the basis 1,X,...,X^(d-1) (C e_j=e_(j+1) except the last column, whose i-th entry is -m/(i+1), indexing from zero). A norm-one f-subset exists mod p. If f<=d-f use k=f and t=1; otherwise use the complementary subset k=d-f and t=T. Consequently det(I-(wedge^k C)/t)=0 mod p. For k=0 the necessary condition is p | (T-1).

Over C, every root of P has modulus strictly larger than 1 by Enestrom-Kakeya (the positive coefficients are strictly decreasing, with consecutive ratios at least m/(m-1)>1). Thus no nonempty subset has product 1. Nor can a proper complementary subset have product T, because the excluded subset would have product 1. Hence the determinant is nonzero rational. Its denominator has only primes <=m, since entries lie in that localization and t is 1 or +/-m. Every candidate prime p>m divides its numerator. The eigenvalue-product identity holds also for repeated roots by triangularization; mod p the same reasoning works over an algebraic closure.

## Boundary-state determinant compression

Write W=wedge^k C on increasing k-subsets of {0,...,d-1}. Every basis vector not containing d-1 maps to the unique subset obtained by increasing all indices by one, with coefficient +1. These nonboundary transitions are acyclic (the largest index strictly increases). Partition I-W/t into boundary (containing d-1) and nonboundary. The nonboundary diagonal block has determinant 1, with inverse the finite geometric sum of its strictly triangular transition matrix. Its Schur complement gives a matrix of size binomial(d-1,k-1) instead of binomial(d,k).

In detail, from boundary a union {d-1}, shift the indices in a up by one to b; replacing the last column by index i not in b contributes coefficient -m/(i+1) times (-1)^(number of b indices >i). Sort b union {i} to c, then repeatedly shift c until its maximum is d-1. If this takes h steps, subtract that coefficient divided by t^(h+1) in the corresponding boundary row. This is precisely the implementation. Combining with complement selection permits k<=floor(d/2); no division by a candidate p is introduced.

## Exact finite audit

The script check_norm_one_orbits.py computes all 12 odd f>=3 cases through m=9. It factors the nonzero numerators and independently proves primality of every factor by recursive Pocklington: the proven part F of p-1 satisfies F^2>p and for each prime q|F a witness verifies a^(p-1)=1 mod p and gcd(a^((p-1)/q)-1,p)=1. The factor products are checked exactly. For each candidate p>m it verifies the product of the modular factors and uses Rabin's irreducibility criterion for each factor, not trusting a factorization heuristic. It computes exact multiplicative orders using complete certified factorizations of (p^f-1)/(p-1) and modular powering. The one additional norm-one factor, m=5,p=2017,f=3, has order 4070307 divisible by 3, which also divides p-1; hence it is excluded. Direct full exterior determinant comparisons for m<=7 cross-check the compressed algorithm.

The five surviving orders are all squarefree (the prime factors are certified by the script), so for odd square n=s^2 and p not dividing n the divisibility condition is equivalent to order|s. For m=8 and m=9 all orders have at least two distinct prime factors: no prime-power tame degree can meet these exceptional conditions. Positive controls, illustrating that the odd-factor exceptions cannot simply be omitted, are n=128210329=11323^2 at (m,p,e)=(6,29,5), and n=6827769=2613^2 at (9,29,4), both satisfying gcd(n,p-1)=1. These examples concern singularity, not a square-discriminant counterexample.

Local execution (Python 3.13.5, SymPy 1.14.0):
```
python3 Yamamura/Research/check_norm_one_orbits.py
PASS 12 certificates 31 prime-factor checks 101 recursive prime proofs
(5, 2017, 3, 4070307, 3)
(6, 29, 3, 871, 1)
(7, 43, 5, 3500201, 1)
(8, 1666211, 3, 2776260762733, 1)
(9, 29, 3, 871, 1)
(9, 356749, 5, 16197659868255972161501, 1)
```
1.93 s, peak 129196 KiB. The submitted script is transcribed from the local replay; fresh checkout not run. Bands 10 and 11 explored but numerator factorization produced very large residuals with incomplete certification; no claim about those bands.

## Ramified discriminant corollary

Suppose additionally p^e<=n<p^(e+1), e>=1, m=floor(n/p^e), H_m(1) != 0 mod p, and no tuple in the table has matching (m,p) with order dividing u. Then
v_p(disc F_n) = a mod 2.
In particular an odd a gives an actual nonsquare discriminant. This also covers ramified primes, which #75 explicitly excluded. For m=8 or 9 and u a prime power, only the separate identity-root exclusion p=761 or p=7129 respectively is needed, together with the standing gcd(n,p-1)=1 and band hypotheses.

Proof: normalize Q=p^e F_n in Z_p[X]. Its reduction is H_m(X)^(p^e), because exactly the terms with j divisible by p^e survive. Write each nth root as z xi with z a tame u-th root and xi a wild p^a-th root. At z=1 omit xi=1 in the product; H_m(1) !=0 ensures all the remaining factors are units. At nonidentity z take the product over all xi; this product belongs to the unramified field Q_p(z) by invariance under its algebraic-closure Galois group fixing z, and is integral there. It is nonzero since F_n has no complex roots on the unit circle (the same strict coefficient argument applies to F_n, with the equal initial coefficients handled by F_n(1)>0 and positive coefficient differences at consecutive indices for n>=3). For each tame Frobenius orbit of residue degree f the total valuation is f times the integer valuation of the fiber product. Nonsingular orbits contribute zero; all singular nonidentity orbits here have even f. Thus the normalized resultant R=prod_{zeta^n=1,zeta!=1}Q(zeta) has even valuation. The derivative is G_n=1+X+...+X^(n-1), and disc F_n=(-1)^(n(n-1)/2) n p^(-e(n-1)) R. Since n is odd, the displayed parity follows.

This parity theorem does **not** prove that a square degree has nonsquare discriminant: a is then even. Nor does even valuation imply that the normalized unit is square. The outstanding pointwise obstruction is still to exhibit a negative unit character or an odd valuation for every remaining odd square degree. The classification merely reduces the singular branches of such a proof.

## Handoff

First unresolved Lean goal: for finite-field z with z^u=1 and gcd(u,p-1)=1, the product of its Frobenius conjugates is one (reuse the candidate in #75); then formalize exterior-power complement and the acyclic Schur complement, verify the finite certificates, and connect the parity argument from #113/#116. Lean/lake/elan were not installed, git ls-remote failed DNS, and no cache, repository tests or verifier were run. Do not mark formal/linked. Next:
```
python3 Yamamura/Research/check_norm_one_orbits.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
No Target, Result, proof graph or route changes.
