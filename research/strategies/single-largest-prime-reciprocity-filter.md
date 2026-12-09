# Reciprocity filter for the single-largest-prime square-seed exception

Refs #1 (target, exploration), #141, #150, #63/#49. Primary role: mathematical research. Candidate only; no target, graph or route changes. This addresses the single exponent case left by #150 rather than extending its square-root-gap estimates.

## 1. Exact new criterion

Let t>=3 be odd, p an odd prime with p=1 mod 8 and ord_p(2)=2t^2, and s=tp. Thus p>t and p is coprime to t. Set f=2t^2, V=Phi_(fp^2)(2). By the LTE criterion in #141, p occurs in V with valuation one and every other prime divisor of V is primitive (has order fp^2). Indeed a nonprimitive divisor r|t would require an order divisible by p^2, impossible since r<p. Therefore V/p nonsquare implies a private odd-valuation prime of C_s=(2^(s^2)+1)/3.

**Theorem (candidate).** Suppose there is an odd prime q such that (p/q)=-1, ord_q(2) divides p-1 or p+1, and ord_q(2) != f. Then V/p is not a square.

Proof: q differs from p and does not divide t, since p=1 mod 2t^2. Write P(X)=Phi_f(X), D=deg P=phi(t^2), which is even. The polynomial identity for p not dividing f gives

    V = P(2^(p^2)) / P(2^p).

Both denominator and numerator are q-adic units: a prime divisor q of P(A) with q not dividing f would have ord_q(A)=f, by reduction of the separable roots of X^f-1 in characteristic q. But A=2^p or 2^(p^2) has order ord_q(2), as this order divides p-1 or p+1 and is coprime to p. Our order exclusion therefore applies.

If ord_q(2)|p-1, both arguments reduce to 2 and V=1 mod q. If ord_q(2)|p+1, the arguments reduce to 2 and 2^(-1) respectively; reciprocity of P gives V=2^D mod q, a nonzero square. Hence (V/p / q)=(p/q)=-1 in either case. Since v_p(V)=1, V/p is a positive integer and must have some odd prime valuation. All its prime divisors are primitive. Such a prime l has order 2s^2; it cannot divide 2^(u^2)+1 for a positive odd u<s, and cannot occur in another factor of C_s to cancel its odd valuation (its order specifies the unique primitive cyclotomic index, and l>s). This proves privacy.

## 2. Practical Jacobi criterion

Choose d>=1, sign sigma in {-1,+1}, and epsilon in {-1,+1}, and let M=2^d+sigma. Require d|(p-epsilon) for sigma=-1 and 2d|(p-epsilon) for sigma=+1. If

    ( (2^d+sigma) / p ) = -1,

then quadratic reciprocity (p=1 mod 4) implies (p/M)=-1. Some odd prime q|M has (p/q)=-1. Its order divides p-epsilon. Its order cannot be f: the condition 2^d=-sigma for an element of order f depends only on f and d (for +1 it is f|d, for -1 it is d=f/2 mod f), so the same condition would hold modulo p, contradicting p not dividing M. Thus the theorem applies. No full factorization of V or M is necessary for existence.

For example, the exceptional condition highlighted in #141, t=9, p=135433, is resolved by q=5: p=3 mod 5, ord_5(2)=4 divides p-1, and 4!=162. Consequently V/p is nonsquare and the seed s=1218897 has a private primitive odd-valuation prime, without evaluating V. This is a seed-rank result, not a discriminant certificate for the degree s^2.

The criterion also gives unconditional necessary congruences for any unresolved exceptional p: p must be 1 mod 3 and a quadratic residue mod 5 and 17 (orders 2,4,8); then p must be a quadratic residue mod 7 and 13 (orders 3,12). If q divides t these statements automatically hold. Orders 2,3,4,8,12 cannot equal 2t^2 for t>=3. These finite restrictions are not asserted sufficient.

## 3. Exact search and consequence

Every candidate p<=10^9 is p=1+8t^2 k, k>=1, with odd 3<=t<=sqrt((10^9-1)/8). For each such pair, verify primality by trial division, 2^(t^2)=-1 mod p, and 2^(t^2/r)!=-1 mod p for every prime r|t. These conditions are equivalent to exact order 2t^2: the order divides 2t^2 but not t^2, so must be twice a divisor of t^2, and a proper divisor divides t^2/r for some r.

Replay: python3 Yamamura/Research/check_single_largest_prime.py

Local Python 3.13.5, 7.07 s, 95756 KiB peak RSS, passed:
- 29,204,401 progression pairs exhaustively enumerated.
- 299 actual exceptional (t,p) pairs; all 299 closed by epsilon=1, d<=27. Maximum recovered witness prime 262657.
- 299 independent direct cyclotomic modular controls using the Mobius product and exact q-adic unit cancellation; 167 additional epsilon=-1 controls.
- No unresolved pair in this range. No probabilistic primality assumptions.

Combining this result with the candidate proofs in #141 and #150 gives private odd-valuation primes for every odd s>1 with largest prime factor <=10^9, including arbitrary exponents. Their C_s squareclasses are jointly independent by triangularity. This corollary depends on those candidate proofs; it is not a newly kernel-checked statement. Larger p are not exhausted. The explicit small q is a witness for V/p and generally does not witness the local discriminant of F_(s^2).

## 4. Handoff and remaining obstacle

Lean/lake/elan unavailable locally. Cache, repository unittest, and verifier NOT RUN; no formal declarations or graph promotions. First Lean goal: for p not dividing f, establish the cyclotomic quotient identity and its reduction at q with q not dividing f and ord_q(2)!=f; then use reciprocity and quadratic character multiplicativity. The finite certificate can be formalized independently using modular exponentiation and trial division.

Next run:
    python3 Yamamura/Research/check_single_largest_prime.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining seed obstacle: prove existence of a reciprocity witness (or an independent odd primitive valuation) for arbitrary p>10^9; the finite search does not imply it. Remaining target obstacle: even full private seed rank would not force a negative character in a degree-dependent admissible band for each odd square. No complete proof/refutation.
