# Discard even Frobenius orbits from ramified valuation parity

Refs #1, #12, #40, #45, #54, #58. Primary role: mathematical research; even-orbit valuation parity arithmetic is Lean verified, while unramified norm/ramified product invariance is not. Graph node target, exploration. Candidate, not Lean-verified.

## Exact claim

Let n≡1 mod 4, p an odd prime dividing n, n=d p^a with p∤d, e=floor(log_p n), b=floor(n/p^e), A=p^e F_n, H_b=Σ_{j=1}^b X^j/j over F_p, G_d=(X^d-1)/(X-1), and t=v_p(A(1)). Assume every irreducible factor of gcd(G_d,H_b) over F_p has even degree (empty gcd allowed). Define
C = #{r in [1,a] : t >= e+a-2r+2}.
Then
v_p(disc(F_n)) ≡ a+C (mod 2).
In particular, odd a and t≤e-a+1 imply nonsquareness even when the normalized resultant is singular at nonidentity roots. For even a the criterion instead requires odd C. We do not claim such a square degree exists in the new strict cases below.

This weakens the full nonidentity nonsingularity condition in #12 and does not require the valuation upper bounds in #40/#45. It complements #58's Taylor calculation. This is not a new proof of arbitrary-degree witness existence.

## Proof

Use the critical-root product disc(F_n)=(-1)^(n(n-1)/2) n Res(G_n,F_n), where G_n=1+...+X^(n-1) is monic (#54 and Cullinan–Gajek-Leonard). Thus v_p(disc)=a-e(n-1)+V, where V is the valuation of the product of A at the nonidentity n-th roots. The middle term is even.

Reduction modulo p gives A=H_b(X)^(p^e): only denominators divisible by p^e survive. Every n-th root factors uniquely as ηξ, with η^d=1 and ξ^(p^a)=1. Fix a nonidentity η. Its unramified Frobenius orbit has degree f=[Q_p(η):Q_p], the degree of the minimal polynomial of its reduction. Write K=Q_p(η), an unramified extension. The product P_η=∏_{ξ^(p^a)=1} A(ηξ) belongs to K by Galois invariance of the entire p-power root set; its valuation is an integer because K is unramified. Nonzero follows from the published irreducibility/separability result for F_n (and its derivative G_n). The product over the Frobenius orbit is Norm_{K/Q_p}(P_η), of valuation f v_p(P_η). Consequently every even-degree orbit contributes even valuation, irrespective of how deep or fractional the individual root valuations are. If the orbit is nonsingular modulo p, every A(ηξ) is a unit and the contribution is zero. All odd-degree nonidentity orbits are nonsingular by hypothesis. This proves that the only contribution to V mod 2 comes from η=1.

For a primitive p^r-th root ξ, 1≤r≤a, put π=ξ-1. Then v_p(π)=1/φ(p^r). Integrating the derivative or expanding binomially gives
F_n(1+π)-F_n(1)=Σ_{j=1}^n binom(n,j) π^j/j.
Since binom(n,j)=(n/j)binom(n-1,j-1), the j-th summand after multiplication by p^e has valuation at least e+a-2s+j/φ(p^r) where s=v_p(j). For fixed s the lower bound is minimized at j=p^s. The sequence e+a-2s+p^s/φ(p^r) strictly decreases up to s=r and strictly increases after r: successive difference is -2+p^(s-r+1). At j=p^r the lower bound is attained, since binom(n-1,p^r-1) is a p-unit (Lucas, or the product formula as p^r divides n). Hence the unique minimum is e+a-2r+1+1/(p-1). There can be no cancellation with A(1), whose valuation t is integral. Each primitive p^r-th root contributes min(t,e+a-2r+1+1/(p-1)). Multiplying by φ(p^r) gives an even integer when t≤e+a-2r+1, and an odd integer otherwise (p^(r-1) is odd). Summing yields V≡C mod 2, as desired.

The proof also gives an unconditional parity reduction without the gcd hypothesis: add the sum of v_p(P_η) over the remaining singular odd-degree nonidentity orbits, one representative per orbit. The even-orbit argument is independent of any strict per-root valuation-transfer hypothesis.

## Strict examples and reproducibility

Exact finite-field factorizations and scalar modular arithmetic:
| n | p | a | e | b | t | C | singular nonidentity factor |
|---:|---:|---:|---:|---:|---:|---:|---|
|693|11|1|2|5|0|0|X²+X+1|
|1221|11|1|2|10|1|0|X²+X+1|
|1365|13|1|2|8|0|0|X²+9X+9|
|2185|19|1|2|6|0|0|X²+15X+1|
|4005|89|1|1|45|0|0|X²+24X+1|

These are strict relaxations of the full nonsingularity requirement, not claims that other methods failed on these degrees. The same finite-field test for 45*89^a works for every odd a≥1: d=45, e=a, b=45, t=0, the only singular nonidentity irreducible factor is quadratic. Thus odd 89-adic valuation for every such exponent. This family is already amenable to other prime witnesses; the delta is the proof obligation simplification, not newly established Galois groups.

The replay independently verifies exact integer cyclotomic resultants at each identity fiber and exact full resultant valuation parity for nine controls (n≤125), including the exception n=21,p=3 with C=1. It verifies the five strict examples via finite-field factorization and exact modular normalized harmonic sums, without computing their full resultants. A capped value t=min(v_p(A(1)),e+a) suffices. Preliminary search for square-degree instances with odd C timed out; no exhaustive or negative conclusion from that search.

Python 3.13, SymPy: replay passed locally. Lean/cache/repository unit tests/verifier NOT RUN (lean/lake/elan unavailable). First formal goal: product over the ramified roots is in the unramified field and its valuation is integral; then norm valuation multiplication by the unramified degree. Link #54 for the discriminant formula and #58 for the Taylor minimum. Reproduce with:
`python3 Yamamura/Research/check_even_frobenius_parity.py`
then `lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`.
No target, active route, graph or generated status change. Universal nonsquareness remains open.
