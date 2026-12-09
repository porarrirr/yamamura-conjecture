# A band-free top cyclotomic seed bridge for actual discriminant norms

Role: mathematical research, target/exploration, refs #1 (scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541950194), #62/#73/#96/#181/#227/#231, #141/#162/#164/#201. The latter seed-independence results concern auxiliary numbers, not the actual norm. No target, result, graph, or route changes.

## Exact candidate theorem (no leading-band condition)

Let n=s^2>1 be odd, F_n=1+sum_{j=1}^n X^j/j, L=lcm(1,...,n), A=L F_n, N_d=Res(Phi_d,A), and P=prod_{1<d|n} N_d. The derivative identity F'_n=(X^n-1)/(X-1) yields disc(F_n)=n L^(1-n) P (the sign is + since n=1 mod 4). Thus P and disc(F_n) have identical rational squareclass. Set R=P/L^(n-1)=prod_{z^n=1,z!=1} F_n(z). Positivity and nonvanishing follow from the conjugate pairing and the elementary 2-adic monomial reduction of A.

Define B to be Phi_(2n)(2) with every prime dividing n removed completely, by repeated gcd with n; assume B>1. This is exactly its primitive part: it is odd, and for any prime p|B, p does not divide 2n. Since X^(2n)-1 is separable modulo p, its cyclotomic factors have disjoint roots, so ord_p(2)=2n, ord_p(-2)=n and p=1 mod 2n. In particular p>n, and L is invertible modulo every B^k. This construction applies equally to prime-square, higher prime-power square and mixed-prime square degrees. In a q-power degree the only possible removed prime is q; in mixed degrees all primes dividing n can simply be removed, no factorization required. No appeal to a primitive divisor theorem is needed for this conditional reduction.

Let T=Z/BZ. The elements (-2)^j, 0<=j<n, are n-th roots in T since Phi_(2n)(2) divides 2^n+1 for odd n. Any pairwise difference is a unit in T because every p|B sees distinct roots. Thus the Vandermonde matrix is invertible in T; equivalently the polynomial X^n-1 factors into these linear factors over T (by monic division successively, using the unit differences). The root order of (-2)^j modulo every p|B is n/gcd(n,j). Applying the same argument to each monic Phi_d (or using its defining factorization and cancellation) gives

    R = prod_{j=1}^{n-1} F_n((-2)^j) mod B,
    N_d/L^phi(d) = prod_{1<=j<n, n/gcd(n,j)=d} F_n((-2)^j) mod B.

All denominators j<=n are units. Unlike a seed Jacobi sign in a restricted band, the right sides evaluate the actual norm, not an auxiliary stand-in.

Let r be this residue and B0 be B with all primes dividing gcd(B,r) removed completely (iterative gcd). If Jacobi(r,B0)=-1, a prime p|B0 has nonresidue R modulo p, hence disc(F_n) nonsquare in Q_p. Conversely Jacobi +1 is inconclusive: it may hide an even number of negative local signs or even powers in B. If B0=1 the Jacobi test is vacuous.

## Singular primes: factorization-free valuation extraction

For any k>=1, lift -2 uniquely to z_k mod B^k satisfying z_k^n=1 and z_k=-2 mod B. Newton lifting from modulus B^k to B^(2k) uses z' = z-(z^n-1)/(n z^(n-1)); the derivative is a unit. Taylor expansion proves the correction; uniqueness follows by factoring z^n-w^n and noting the quotient reduces to the unit n z^(n-1). The same pairwise unit differences persist, so the preceding product formulas hold with z_k^j modulo B^k. Let r_k be the full product and g_k=gcd(B^k,r_k). Because L is a unit, g_k=gcd(B^k,P). If g_k=g_(k+1), then for each p|B, min(k v_p(B),v_p(P))=min((k+1)v_p(B),v_p(P)), forcing v_p(P)<=k v_p(B). Thus g_k is exactly the B-supported part of P. Stabilization is guaranteed for fixed n because P is a positive integer. If the stabilized gcd is nonsquare, some p|B has odd v_p(P) and is a genuine discriminant witness. This is a factorization-free sufficient criterion, valid also when several layers vanish; it measures total valuation, not an individual layer. It can be expensive and does not imply every n satisfies the test.

## Exact replay and obstruction

Hard quarter means M=2^floor(log2 n), 6M<=4n<7M (b=6 in the eight-half-step notation). Four exact composite-modulus tests:

| n | bit length B | gcd(B,r) | Jacobi(r,B0) |
|---|---:|---:|---:|
| 25 | 20 | 1 | +1 |
| 49 | 42 | 1 | -1 |
| 441 | 253 | 883 | +1 |
| 841 | 812 | 1 | -1 |

At n=25 both primitive primes 251 and 4051 have negative actual local character, so their Jacobi signs cancel. At n=441, B is not factored; a single composite Newton lift modulo B^2 gives gcd(B^2,r_2)=gcd(B,r)=883, proving the actual discriminant nonsquare without any band condition or factorization of B. Independent prime-specific lifting gives one singular primitive root (j=404, order 441), F_n(z)/883=834 mod 883 and R/883=754 mod 883. This is an alternative certificate, not a newly covered degree.

Crucially at n=441, p=3529 is a primitive odd-valuation factor of Phi_882(2), private among square seeds C_t for t<21, but all eight actual norms are nonzero quadratic residues mod p. Therefore even a maximum-index private prime of odd valuation can fail as a local witness. At n=49, the lower-index private p=43 also fails. Details in research/failures/top_seed_private_prime_transfer.md. #231's ramified unit projection is complementary; the present bridge is unramified above n and uses the actual full resultant rather than band selection.

## Verification and outstanding goal

Standalone exact Python 3.13.5 / SymPy 1.14.0 replay PASS: four composite modulus tests; three independent modular resultants families (12 individual layer checks); the lower-index pair; singular lift and composite gcd stabilization. Replay:

    python3 Yamamura/Research/check_top_cyclotomic_transfer.py

Source transcribed into the PR; fresh checkout replay not run. Lean/lake/elan absent; cache, repository unit tests and verifier NOT RUN. Exact primitive-root order and unit shifted-root differences in integral-domain factors are kernel-checked in `Yamamura.Research.PrimitiveRootUnitDifferences`. First remaining formal obligation: transport these differences through the coprime-factor CRT decomposition in ZMod B; then root factorization, resultant product, Newton lift and gcd stabilization. Next run lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No formal or linked promotion.

Remaining mathematical obligation: for every hard square n, prove either a nonsquare supported part of P or a negative unit character at some primitive seed prime (or find an alternative source of a genuine witness). Neither private seed independence nor a nontrivial B proves this; the prime-specific counterexamples rule out a uniform transfer of every private prime. The two sufficient tests may both fail; no universal assertion is made.