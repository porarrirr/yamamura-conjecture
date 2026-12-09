# Reflection pairing for square exponents in arbitrary leading bands

Refs #1 (target, exploration), #151 (second-band discriminant bridge), #172 (arbitrary-band periods), #202 (arbitrary-band resultant compression). Primary role: mathematical research. Scope comment: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541662900.

## Claim and proof candidate

Let p be an odd prime, 2 <= m < p, and let P_m(X)=sum_{j=1}^m X^(j-1)/j in F_p[X]. Suppose P_m(1) != 0. Its constant term is 1, hence all roots alpha in an algebraic closure are nonzero. Include multiplicities in the root list. Define G_b(X)=1+...+X^(b-1) for positive b and C(b)=product_alpha G_b(alpha) in F_p. For integer b, extend this definition using G_b(alpha)=(alpha^b-1)/(alpha-1). Then

C(-b)=(-1)^(m-1) (product alpha)^(-b) C(b).

By Vieta, product alpha=(-1)^(m-1)m. For odd b this simplifies to **C(-b)=m^(-b) C(b)**, including when C(b)=0. In particular if Legendre(m,p)=-1, the quadratic characters of C(b) and C(-b) are opposite.

Let T be the lcm of the multiplicative orders of the roots. Suppose T=2^epsilon A B, epsilon in {0,1}, A has only prime factors 1 mod 4, and B has only prime factors 3 mod 4. These factors are coprime. Restrict to odd root parameters s with s^2 divisible by B. There is an invertible j modulo A with j^2=-1 (Hensel/CRT, also when A=1). Map s to the unique odd residue s' modulo 2AB with s'=js mod A and s'=s mod B. This map is a bijection of the restricted residue set (not necessarily an involution on s; it is a reflection on square exponents). Then s'^2=-s^2 mod T. C(s'^2) and C(s^2) have opposite characters. Consequently exactly half of the nonsingular residue classes in this restricted set are negative. If the nonsingular set is empty this statement is vacuous. A sufficient nonvacuity condition is that every root of odd order has an order divisible by a prime factor of A: choose s coprime to A and divisible by B. Even-order roots cannot have order dividing odd s^2.

Special case: q prime with q=1 mod 4, all root orders divide 2q, no root 1, and at least one root has order q. Then C(s^2)=0 iff q|s, since every odd order is q. For odd s, its character depends only on s mod q. Exactly (q-1)/2 classes are negative, one zero, and (q-1)/2 positive. The existence of a root of order q can also be inferred from the reflection identity at b=q if the other assumptions hold. No p=2q+1 restriction is needed.

## Bridge to the original discriminant

Let n=s^2 for odd positive s, e>=1, m p^e <= n < (m+1)p^e. Since m<p, p^e is the largest power of p at most n. Over Z_(p), p^e F_n has integral coefficients and reduction H_m(X)^(p^e), where H_m=X P_m. The monic derivative G_n=F_n' has degree n-1. By the root formula for the resultant and multiplicativity,

Res(G_n,p^e F_n) mod p = Res(G_n,H_m)^(p^e)
= (m^(-(n-1)) C(n))^(p^e).

Here Res(G_n,X)=1 because n is odd, and the resultant reversal sign is +1. The scalar m^(-(n-1)) is a square. Since n=1 mod 8, the discriminant identity disc(F_n)=n Res(G_n,F_n) holds (the sign is +1). Thus disc(F_n) and Res(G_n,p^e F_n) have the same square class over Q_p: n and p^(e(n-1)) are squares. A negative character proves nonsquareness, even if p divides s. A positive character proves local squareness by Hensel's lemma. Zero is not classified by this argument.

This bridge is a mathematical proof candidate; #202 supplies a separately reported verified arbitrary-band reduction, not merged on main at time of scope.

## Exact five-prime example

All five following monic polynomials m P_m split into the displayed distinct linear factors. All root orders divide 2q and at least one root has order q. Legendre(m,p)=-1 in each row.

| p | m | q | roots modulo p | negative / zero / positive odd-root classes |
|---:|---:|---:|---|---:|
| 11 | 2 | 5 | 9 | 2 / 1 / 2 |
| 103 | 3 | 17 | 23,27 | 8 / 1 / 8 |
| 587 | 5 | 293 | 62,106,410,448 | 146 / 1 / 146 |
| 347 | 7 | 173 | 19,33,74,114,178,217 | 86 / 1 / 86 |
| 9587 | 6 | 4793 | 1311,2513,5023,7028,9050 | 2396 / 1 / 2396 |

The q's are pairwise coprime. Thus in any common band interval, the odd s residues modulo M=20650952045 have independent characters by CRT. Exactly 19823260754 of M classes have at least one negative character, about 95.9919945%. Among classes nonsingular at every prime, precisely 31/32 have a negative character. On any complete interval of 2M consecutive integer s values the counts are exact; on partial blocks the absolute discrepancy is at most M odd roots. This is not a global density of square degrees.

The common band interval is nonempty even inside the unresolved third dyadic quarter. Use exponent vector (11746,6077,4418,4815,3072) in table order, t=40635, and set

L=max(3*2^(t-1), m_i*p_i^e_i for i=1..5),
U=min(7*2^(t-2), (m_i+1)*p_i^e_i for i=1..5).

Exact integer replay shows that ceil(sqrt(L)) through floor(sqrt(U-1)) contains more than 2M consecutive integers (interval length has 20314 bits). All 32 prescribed nonzero sign patterns are realized by CRT in this interval; in particular the all-positive pattern gives a genuine limitation of these five primes, not a counterexample to Yamamura. Concrete smaller hard-quarter certificates (p,e,n): (11,3,3249), (103,3,3294225), (587,2,1729225), (347,2,844561), (9587,5,485920126330616489521).

There are infinitely many such common intervals of increasing root length: choose a closed subinterval strictly inside (log L, log U). By simultaneous Dirichlet approximation of log 2/log p_i there are arbitrarily large integers k such that k log 2 is arbitrarily close to an integer multiple h_i log p_i for every i. If the approximating denominators stay bounded, an exact common period exists and its multiples suffice; otherwise take an unbounded subsequence. Translate the chosen subinterval by k log 2, increasing the dyadic exponent by k and band exponents by h_i. For errors smaller than the initial strict margin, the translated subinterval lies within all bands and the dyadic quarter. Its length in the root variable tends to infinity. Consequently each prescribed residue pattern is attained infinitely often. No rational independence of reciprocal logarithms is assumed.

## Verification and limits

Replay: node Yamamura/Research/check_square_exponent_reflection.js

Executed the exact replay function in hosted V8 before committing its source: PASS (five factorizations and order certificates, 5281 reflection/zero tests, 500 independent quotient multiplication determinants for odd exponents 1..199, five hard-quarter examples, 32 CRT patterns across the exact huge overlap, including all-positive). The first replay erroneously required p=2q+1, which rejected p=103; corrected to 2q | p-1 plus exact root-order checks and reran successfully. Standalone Node invocation/fresh checkout not run. Python 3.13.5/SymPy independent exploratory calculations confirmed the root lists, order lists, sign counts and smaller hard-quarter examples. An exploratory attempt to print the full huge decimal interval hit the Python integer-string conversion limit; the committed replay uses binary lengths and exact BigInt inequalities instead.

Lean/Lake/Elan not present on PATH in the local container; project cache, tests and verifier not run. No formal declarations or links claimed. The reflected-exponent geometric identity is kernel-checked in `Yamamura.Research.NegativePeriodReflection`. First remaining Lean obligation: instantiate it using alpha^T=1 and alpha !=1, then multiply over a multiset using Vieta, prove the finite CRT bijection, and connect the #202/#151 bridge. Next commands: node Yamamura/Research/check_square_exponent_reflection.js; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py.

The pointwise theorem still needed is an admissible negative character or odd valuation for **every** remaining odd square. The pairing is exact but does not force a prescribed root to have negative sign, and the all-positive CRT example shows why the five fixed primes alone are insufficient. A possible next step is a growing family of admissible root-order periods, or a degree-dependent argument guaranteeing that a given s cannot simultaneously occupy all positive/singular classes. No claim of new degree coverage relative to other finite searches; no graph, target, Result or active-route edits.