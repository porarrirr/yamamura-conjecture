# Single odd valuation rows at 61 in nine harmonic bands

Refs #1 (target/exploration), #30/#86/#97/#101/#107/#151/#199/#218 (unramified orbit and digit methods), #231/#235/#253–#256/#283/#284/#289/#290/#291/#300/#302/#306/#315/#319/#320/#323/#338/#340/#341/#342/#348; concurrent #352–#354. Primary role: mathematical research. Scope comment 7548477292.

This is a partial theorem for the actual constant-1 harmonic polynomial, NOT a proof for every composite square. The contribution is a new set of nine exact single-coordinate parity-row certificates at p=61; the orbit and prefix method is credited to the earlier PRs. No assertion of priority for the general method.

## Statement

Let n=s² be an odd square, p=61 not dividing s, e=floor(log_p n)>=2, m=floor(n/p^e), and t=floor(n/p^(e-1))-pm. Let L=lcm(1,...,n), A=L(1+sum_{j=1}^n X^j/j), and R_d=Res(Phi_d,A) for d>1 dividing n.

If one row of the following table applies, D divides s, and t is not in the excluded set, then v_p(R_D)=1 and v_p(R_d) is even for every other d|n, d>1. Thus M_n(p,.) is precisely the D-coordinate unit vector, M_n 1 != 0, and the actual discriminant is nonsquare by the existing odd-square resultant reduction. This permits arbitrary additional prime factors/exponents of s, subject only to the stated conditions. In particular, no bound on complementary conductors or independence assumption is needed.

| m | singular residue r | D=ord_61(r) | excluded t |
|---:|---:|---:|---|
| 3 | 42 | 15 | none |
| 4 | 16 | 15 | 24,32,37,47 |
| 5 | 22 | 15 | 0,5 |
| 13 | 12 | 15 | none |
| 24 | 9 | 5 | 37 |
| 26 | 16 | 15 | 10,46 |
| 34 | 34 | 5 | 43 |
| 38 | 58 | 5 | 33 |
| 53 | 20 | 5 | 21,37 |

In band 3 all other actual factors are even stronger: p-units. The other rows only assert even valuations on complementary factors, not nonsingularity. The exceptional digits are outside this theorem, not counterexamples.

## Proof

Work in an unramified splitting field of X^n-1 over Q_p; unramifiedness follows from p not dividing n and Hensel lifting of the roots of unity over finite fields. Since v_p(L)=e, A and B=p^e F_n differ by a p-adic unit. Hence evaluation valuations agree. For any root of unity z of order d|n, reduction preserves order, and the Frobenius orbit has length f=ord_d(p). Norm valuations are sums of f times the integral evaluation valuations over Frobenius orbits. In particular every even-degree orbit contributes an even valuation regardless of its depth.

Modulo p, B(X) equals H_m(X^(p^e)), where H_m(X)=sum_{a=1}^m X^a/a over F_p. Frobenius is a bijection, and because H_m has coefficients in F_p, the zeros are precisely those of H_m. The nonidentity roots under consideration have odd order. For each table row, remove from H_m all powers of X, X-1 and X-r, leaving g. The exact certificates are H_m(r)=0, ord_p(r)=D, and
    gcd(g, X^((p^j-1)/4)-1)=1 for every odd j <= deg(g).
For odd j, v_2(p^j-1)=2, so this exponent is the odd part of p^j-1. Any remaining nonzero root of odd order and odd minimal degree j would violate the corresponding gcd. Conversely, this certificate does not assume anything about even-degree roots. The checker establishes the finite identities by modular exponentiation and polynomial Euclidean gcd over F_61. To avoid large exponents, compute u=X^15 mod g, v_0=1, v_j=v_(j-1)^61 u mod g. The exponent of v_j is (61^j-1)/4. Thus the only odd-degree, odd-order, nonidentity singular root is r. Since D divides s, it occurs in the actual D-th conductor. All odd-degree orbits in other conductors are nonsingular.

The unique lift z of r as a (p-1)-th root of unity is a D-th root, and z^p=z. Modulo p² it is z=r^p mod p²: Fermat gives r^(p(p-1))=1 mod p², and uniqueness follows from the derivative of X^(p-1)-1 being a unit at r. The exact truncated sum modulo p² is
    B(z) = sum_{a=1}^m z^a/a + p sum_{1<=b<=pm+t, p∤b} z^b/b (mod p²).
Indeed e>=2 kills the constant and all denominators with valuation <=e-2; the remaining denominators have precisely valuations e or e-1. In their powers of z, any p-power multiplier can be removed using z^p=z. Define h_t=sum_{j=1}^t r^j/j in F_p, and let C be the least nonnegative representative mod p² of the first sum (computed using inverses mod p²). Since H_m(r)=0, p divides C. Grouping b=kp+j gives
    B(z)/p = C/p + (sum_{k=0}^{m-1} r^k) h_(p-1) + r^m h_t (mod p).
The finite table is exactly the zero set of this expression, independently checked by direct denominator-normalized summation. For every other t the valuation is exactly one. Because D divides p-1, every D-th primitive root has residue degree one; the certificate gives only one singular such root, so v_p(R_D)=1, not just odd. Other conductor valuations are even by the orbit argument above. This proves the stated unit row and nonzero all-one image. The result is about the actual integral norm factors, not auxiliary Band-2 seeds.

In band 3, H_3 is a nonzero scalar times X(X-42)(X-48), and 48 has even order six. No other nonidentity odd-order roots occur even in extension fields. Therefore v_p(R_d)=0 for all d!=15 in this band.

## Infinite hard-quarter subfamilies

For each row and any allowed t, take a compact interval of positive length strictly inside (m+t/p, m+(t+1)/p). Since log_2(p) is irrational, the rotations e log_2(p) modulo 1 are dense and hit an open interval placing a smaller compact subinterval wholly within the third dyadic quarter. This happens for infinitely many unbounded e. In the resulting degree interval (constant endpoints times p^e), the interval of square roots has length proportional to p^(e/2), tending to infinity. It therefore contains odd multiples of D coprime to p, and even roots in any fixed compatible congruence progression. All sufficiently large such roots are composite. Thus each row yields infinitely many hard-quarter composite square degrees, with no fixed upper bound on root size. This does not contradict #323/#338/#342: a fixed local row need not succeed for arbitrary prescribed degrees.

## Verification and limitations

Local Python 3.13 / SymPy exact checker PASS: 93 odd-order gcd certificates, 549 digit residues, 49 independent direct full normalized sums, nine exact hard-quarter examples (one per row). First unoptimized implementation timed out; the recurrence version passed. Example n=63704375384031582697225=252397257085² in band 24 at e=12, t=0. No claim of new coverage relative to all earlier PRs, and no giant integer norm computed: the reduction is an exact finite-field/p-adic proof.

Lean 4.36.0 now compiles `Yamamura.Research.P61SingleOddRows` with no `sorry` or added axioms: kernel-checked inverse and harmonic digit arithmetic, all nine exception tables, exact large hard-quarter dimensions, and replay dimensions. Finite-field gcd certificates, singular orbit isolation, unramified norm valuation orbit lemma, unit-vector row extraction, complementary unit conditions, actual resultant bridges, and adaptive witness selection remain unformalized. Local verification: PASS Python/SymPy checker (93 odd-order gcd certificates, 549 digit values, 49 independent full normalized sums, 9 hard-quarter examples); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft under AGENTS.md. First formal goal: compile the arithmetic table, then finite-field gcd certificates and unramified norm valuation orbit lemma. No Target/Result/graph/route/STATUS/verifier changes or formal promotion.

Replay:
    python3 Yamamura/Research/check_p61_single_odd_rows.py
    lake exe cache get
    lake env lean Yamamura/Research/P61SingleOddRows.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining pointwise obligation: for every prescribed hard composite square outside these hypotheses, find a nonzero all-one row or another squareclass obstruction. In particular no bound excludes common large odd support, D=1 for prime squares, or complementary cancellation in unrestricted growing sign pools of #348. The nine rows are a strict partial result, not a resolution of the conjecture.

## Lean verification status

`Yamamura.Research.P61SingleOddRows` now compiles under Lean 4.36 and is kernel-checked: all nine finite digit-exception tables (`exceptions3` through `exceptions53`, including the exception-free bands 3 and 13) verified by kernel `decide` with the exact Newton-lift inverse and normalized harmonic digit recurrence. Registered as graph node `p61-single-odd-rows-input`. Finite-field gcd certificates, the unramified norm valuation orbit lemma, and the actual valuation matrix row extraction remain unformalized.
