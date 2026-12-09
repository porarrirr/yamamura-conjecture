# Degree-dependent value-modulus witnesses without a leading-band condition

Refs #1 (target/exploration), #151, #174, #202, #213, #227, #228 and #87. Role: mathematical research. Scope comment on #1: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542053444. No graph or fixed-target change.

## Exact reduction

Write n=s²>1, s odd, L=lcm(1,...,n), F=1+sum X^j/j, G=L F, Q=1+X+...+X^(n-1), P=Res(Q,G). The discriminant identity (cf. #151) is disc(F)=n L^(-(n-1)) P, hence [disc(F)]=[P] in every local squareclass group. P is nonzero: at a nontrivial nth root z, (1-z)F(z) has real part >0 (expand the differences of the decreasing coefficients, with strictly positive coefficient at z). For all integer a let A=G(a) and B=(G(X)-A)/(X-a) in Z[X]. Put V=Q(a) Res(Q,B). If A != 0, then

    P = V mod A.

Proof: Q is monic, so the resultant is the determinant of multiplication in Z[X]/Q. Reduce modulo A, use G=(X-a)B mod A and multiplicativity; Res(Q,X-a)=(-1)^(n-1)Q(a)=Q(a). No separability or degree-preservation assumption on B is needed.

For any positive odd divisor M>1 of |A|, Jacobi(V,M)=-1 implies there is a prime p|M with odd v_p(M) and (P/p)=-1. Thus p is an actual local nonsquare witness, even if it is not admissible in band two or three. If gcd(M,L)=1 then every such p>n. This construction only requires modular polynomial arithmetic and a Jacobi computation to prove existence; factoring M is needed if an explicit p is requested. At a=1, Q(a)=n is a square and A=L(1+H_n). At a=-1, Q(a)=1 and A is an alternating harmonic value.

Singular variant: for any odd p|A, if V!=0 and v_p(A)>v_p(V), then P/V is in 1+p Z_p, hence is a square in Q_p by Hensel. In particular, odd v_p(V) certifies nonsquareness regardless of band, and even v_p(V) with negative normalized unit character also certifies it. This is an exact sufficient condition, including p|n. If valuations tie or V vanishes, the condition gives no conclusion. A p dividing A alone need not divide P: the root at a is not generally critical. The congruence handles this without assuming a collision. This variant is proved algebraically here, not instantiated by a new singular degree.

## Factorization-free modular certificate

For monic Q and arbitrary modulus M, compute Res(Q,B) modulo M by Euclidean remainder steps whenever the divisor leading coefficient is a unit. For f,g of degrees d,e and nonzero remainder r of degree c,

    Res(f,g)=(-1)^(de) lc(g)^(d-c) Res(g,r).

This follows from the product over the roots of g and the identity f=r mod g. It holds over Z/M with unit leading coefficients (e.g. by the determinant identity for monic polynomial quotient rings); a nonunit coefficient must stop the algorithm or trigger a justified coprime splitting of M. The replay deliberately stops on nonunit steps. Constant divisors use Res(f,c)=c^deg(f). The evaluation quotient B is built by synthetic division in O(n) operations. No actual enormous integer discriminant is computed in the large examples.

## Reproducible exact results

All four listed degrees 25,49,441,841 lie in b=6. The modulus M is the odd part of |G(a)| divided by the indicated strip. Every row has gcd(M,L)=1; therefore negative rows prove existence of a prime >n. A positive Jacobi symbol is not a local coverage certificate.

| n | a | strip | decimal digits M | Jacobi(V,M) |
|---:|---:|---:|---:|---:|
|25|1|3|11|+1|
|25|-1|1|10|-1|
|49|1|1|23|-1|
|441|1|319|190|-1|
|441|-1|5|190|-1|
|841|1|1|368|+1|
|841|-1|1|366|+1|
|841|3|729|762|-1|

The 190- and 762-digit moduli were not factored. The last row shows why varying the evaluation point matters. Explicit prime certificates from G(1): at n=25, p=73 and 277 give P mod p =33 and 26; at n=49, p=44997761 gives P mod p=14550462. Each is certified prime by trial division and negative by Euler criterion. These are new routes to previously covered degrees, not new total degree coverage.

Replay (Python 3.13.5, SymPy 1.14.0): python3 Yamamura/Research/check_harmonic_value_jacobi.py. Equivalent local source passed 12 exact integer resultant congruences, 48 independent modular comparisons, three explicit prime certificates and eight Jacobi rows; 18.50s / 131524 KiB. No fresh checkout replay. Lean/lake/elan unavailable; cache, repository tests, verifier and kernel proof NOT RUN. No Lean declaration is claimed.

## The prior barriers and the remaining obligation

- #227: n in b=6 gives P=1 mod 8, so P really is a square in Q_2. No higher 2-adic congruence can give a local witness.
- Fixed prime set: independently recover the obstruction using #151/#202's reduction. For each fixed odd p choose s=1 modulo p and all p^f-1 for 1<=f<=p-1. At n=s²>p, write p^e<=n<p^(e+1), m=floor(n/p^e). The reduced normalized F is H_m(X)^(p^e), H_m=sum_{j=1}^m X^j/j. At every root alpha of H_m, Q(alpha)=1: at 0 this is immediate; at 1 use n=1 mod p; elsewhere use alpha^(n-1)=1 by the finite-field order bound. Thus Res(H_m,Q)=lc(H_m)^(n-1), a nonzero square. The scaling exponent e(n-1) is even, so the actual discriminant is a local square. One CRT progression of s works for every p in a finite set, and each sufficiently large third-quarter interval of real square roots contains an integer of that progression. This is not a counterexample to the global conjecture; cf. #87.
- #151/#174/#202 reduce unit characters in eligible bands, but a negative symbol at a prime dividing a shifted cyclotomic value does not impose its band. The value-modulus construction instead uses a congruence of the actual discriminant and avoids the band issue entirely for the primes it certifies. #213 and #228 remain finite/density evidence, not pointwise guarantees.

**First unresolved mathematical obligation:** prove for every b=6 odd square n that some a and odd divisor M|G(a) have negative Jacobi(V,M), or that the singular valuation criterion or another independent route supplies a witness. This is not established. In particular n=841 refutes the two fixed full-modulus sign criterion (see failure note), and no upper bound on an evaluation point producing a negative sign has been proved. Do not assume that a nonsquare discriminant exists when choosing a; that would be circular. The criterion at a=1 alone is not proved exhaustive either.

First formal goal for handoff: prove the monic quotient resultant congruence and the squareclass transfer lemma. Then formalize the modular remainder certificate and integer Jacobi-to-prime existence. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Keep the target/route/graph unchanged until checked integration.
