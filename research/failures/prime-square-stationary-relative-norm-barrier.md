# Stationary cyclotomic interpolation with the actual upper norm fixed

Refs #1 (target/exploration, scope comment 7545605485), #251/#253/#262/#268/#275/#301/#305/#307/#310/#312/#318/#325/#327/#328. Latest PR metadata reviewed through #329. Role: mathematical research; prose proof and independently replayed exact arithmetic certificate. No target proof is claimed.

## The obstruction theorem

Let q be an odd prime, n=q², L=lcm(1,...,n), A=L F_n, K=Q(zeta_q), E=Q(zeta_q²), with zeta_q=zeta_q²^q. Put a=A(zeta_q), b=A(zeta_q²), c=N_{E/K}(b), U=N_{K/Q}(a), V=N_{E/Q}(b). Assume a,b nonzero (as for the actual harmonic critical values; their norm factors are positive). Let sigma generate Gal(K/Q).

Let S be any finite set of rational primes other than q. For each p in S assume U V is a nonzero square in Q_p, and that v_p(U/V) is divisible by 2 f_p, where f_p=ord_q(p). (The latter assumption is automatic when f_p is odd or both norms are p-units; it is not asserted for arbitrary even-f singular primes.) Fix any positive coefficient precision k_p for p in S and k_q at q.

Then there is B in Z[X], of degree at most 2(n-1)-1, with all of:
* B-A belongs to p^k_p Z[X] for p in S and to q^k_q Z[X].
* Phi_{q²}² divides B-A in Z[X]. In particular the actual upper value b, all upper prime-ideal valuations, and V are unchanged exactly.
* Q_n=(X^n-1)/(X-1) divides B' in Z[X]; every original nonidentity critical root remains stationary.
* Res(Phi_q,B) Res(Phi_{q²},B) is a nonzero integer square. In fact the new lower value can be chosen as c v² w/sigma(w), v,w in K^*; its rational norm is V times N(v)².

This is an obstruction to using stationarity, genuine relative norms, upper prime-ideal support and finitely many local coefficient congruences **without the exact degree and harmonic coefficients**. It is not a counterexample to the original target, does not match an arbitrarily prescribed coarse height bound, and does not exclude approaches using the exact equation A'=L Q_n. For degree <=n, stationarity instead forces B'=lambda Q_n, so this interpolation freedom is unavailable. This qualification is essential.

## Proof

1. At p != q, the local algebra K tensor Q_p is a product of unramified degree-f_p fields. Its norm image is precisely p^{f_p Z} Z_p^*: each field has valuation norm f_p and surjective unit norm (finite-field norm and successive principal-unit lifts). The norm of a/c is U/V, a local square by the hypothesis on UV. Choose a square root r in Q_p; its valuation is divisible by f_p, so r lies in the norm image. Choose v_p with norm r. The norm of (a/c)/v_p² is 1. Cyclic Hilbert 90 gives w_p with (a/c)/v_p² = w_p/sigma(w_p) in the local etale algebra. For the product algebra this follows by choosing the components successively along the cyclic permutation, with the final compatibility equation in the decomposition-group field supplied by ordinary Hilbert 90. Thus c v_p² w_p/sigma(w_p)=a exactly in every local component.

2. At q, L/q²=u is a q-adic unit. The term X^{q²} has coefficient u; all other coefficients of A are divisible by q. Both a and b reduce to u in the respective residue fields F_q. The relative norm c reduces to u^q=u since E/K is totally ramified of degree q. Hence a/c is 1 modulo the maximal ideal of K at q. By Hensel (q odd), take v_q²=a/c and w_q=1. No local norm-image assumption is needed at q.

3. Weak approximation in K gives nonzero global v,w simultaneously arbitrarily close to the prescribed local components at S union {q}. The map (v,w) -> a'=c v² w/sigma(w) is continuous there, and N(a')=V N(v)² by invariance of the field norm under sigma. Take sufficiently fine precision that the Hermite interpolation below gives the requested coefficient precision. To make a' integral, write D a' in O_K with integer D prime to all tested primes (possible since a' is integral there). Choose positive integer t divisible by D and congruent to 1 modulo sufficiently large powers of all tested primes, by CRT. Replace v by t v and a' by t²a'. This maintains the approximations and norm identity. Now a' is integral globally.

4. Hermite CRT in Q[X]: the map from polynomials of degree <2(n-1) to values and first derivatives in K and E at the designated roots is a linear isomorphism. Indeed modulo Phi_d², a polynomial u+Phi_d h has value u(zeta_d) and derivative u'(zeta_d)+Phi_d'(zeta_d) h(zeta_d); Phi_d' is invertible modulo Phi_d in Q[X]. The two squared moduli are coprime. Interpolate delta with value a'-a and derivative zero in K, and value and derivative zero in E. Put B=A+delta. The inverse linear map is p-adically continuous, so sufficiently fine approximation of a' to a at S and q ensures the requested coefficient congruences. More explicitly, the interpolation matrix has denominators divisible only by q: away from q the cyclotomic factors are distinct and separable modulo p, so all the required polynomial inverses are integral over Z_p. Since a'-a is integral and the other three data are zero, delta is integral at every p != q. At q integrality follows from the chosen precision. Hence delta, B in Z[X]. The divisibilities follow from the vanishing data, monicity, and A'=L Q_n. Finally the product of resultants is V² N(v)², a nonzero rational square which is an integer, hence an integer square.

5. This retains the upper norm and its exact actual ideal factorization, unlike the abstract CRT/Linnik construction in #325. It also preserves the complete first jets at upper critical roots, the stationarity equations at every original critical root, and the prescribed precision of *every coefficient*, not just norm residues. It does not preserve degree n, exact lower harmonic equations, or an archimedean bound. It does not prove the existence of a local-square pool satisfying the hypotheses for an unresolved degree; the theorem is conditional on the stated local data only.

## Exact control at a genuine hard-quarter degree

q=5, n=25, p=601 (601=1 mod 25), U mod 601=475, V mod 601=474, both quadratic nonresidues. The original actual product is not an integer square (independently checked); both U,V are 1 mod 8. The checker constructs an integral B of degree 47 with actual upper factor unchanged, B'=0 at all 24 original nonidentity roots, coefficients congruent to A mod 601 and mod 5, and the new norm product exactly square, not just modulo a prime. It computes c as Res_X(X^5-Y,A(X) mod (X^5-Y)) modulo Phi_5(Y), uses split cyclic recursion at 601 and Newton lifting in K at 5, CRT, denominator clearing and Hermite CRT. The first attempted symbolic resultant without reducing the second operand produced a sign inconsistent with the q-residue, so the checker explicitly reduces before taking the monic resultant. The exact replay with Python/SymPy 1.14.0 passed. No newly solved degree is claimed.

## Remaining obligation

The actual A has degree n and derivative exactly L Q_n, not merely divisible by Q_n. A successful next step must exploit the rigid coefficient vector or exact derivative/degree relation in an essential way to bound the common odd-valuation support, or rule out the D=1 branch. In particular, the construction does not satisfy #301's quantitative common-kernel lower bound by design, nor #328's residual-mass budget as an added independent hypothesis; it instead identifies a precise limitation of norm/critical-root/local-jet data. No GRH constant improvement is claimed.

Lean candidate formalizes only the elementary norm-one twist identity; local norm-image, weak approximation and Hermite interpolation remain prose. Lean/lake/elan unavailable; git DNS failure; cache, repository tests, verifier and fresh-checkout replay NOT RUN. Replay checker, then the Lean command and project verifier in the PR body.

## Lean verification status

`Yamamura.Research.PrimeSquareStationaryBarrier.norm_one_twist_product_square` now compiles under Lean 4.36 and is kernel-checked: the norm-one twist identity preserving squareclass of the norm product. Registered as graph node `norm-one-twist-input`. Local split Hilbert 90, norm images, weak approximation, and integral Hermite CRT remain unformalized.
