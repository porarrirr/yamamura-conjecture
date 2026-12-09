# Ramified parity without lifting even-degree singular orbits

Refs #1 (target/exploration), #2, #12, #15, #40, #45, #100. Primary role: mathematical research; residue-degree weighted parity arithmetic is Lean verified, while local norm/Taylor valuation is not. Candidate, not Lean-verified. The Taylor and local-norm ingredients are already in #12 and #15; the delta is a weaker nonidentity hypothesis, exact parity formula, and eight additional singular leading-band certificates for ramified primes. No route/graph/target edits.

## Theorem candidate

Let n=p^a d be odd, p odd prime, a>=1, p not dividing d, h=floor(log_p d), e=h+a, b=floor(d/p^h). Set A=p^e F_n, G_j=(X^j-1)/(X-1), H_b=sum_(k=1..b) X^k/k in F_p[X], and t=v_p(A(1)). Assume **every irreducible factor of gcd(G_d,H_b) over F_p has even degree** (gcd=1 allowed). Then

    v_p(disc(F_n)) = a + min(a,max(0,floor((t-h)/2))) (mod 2).

In particular if H_b(1)!=0, every odd a certifies a nonsquare discriminant, without requiring the nonidentity resultant to be nonzero modulo p. No assertion about normalized unit in the even-parity case.

Proof: all critical values are nonzero. Indeed at an nth root z!=1 (nonreal for odd n), F_n(z)=1+integral_0^1 z(1-u^n)/(1-uz) du, whose imaginary part has the sign of Im(z). At z=1 the value is positive. The reduction A=H_b^(p^e) follows by extracting exactly the terms k divisible by p^e.

For each irreducible factor g of X^d-1 mod p, with residue degree f, lift one root omega to the unramified degree-f extension K/Q_p. The exact-order p^j roots xi (j=0,...,a) give factors Norm_(K(xi)/Q_p)(A(omega xi)); exclude (omega,xi)=(1,1). For j>=1 the polynomial Phi_(p^j)(1+T) is Eisenstein over K, so K(xi)/K is totally ramified. Consequently its norm valuation over Q_p is f times an integer, including j=0. If f is even the contribution is even at every depth, no matter how singular the factor is. For odd f and omega!=1 the hypothesis implies A(omega xi) is a unit: its residue is H_b(bar omega)^(p^e), as bar xi=1. Thus only omega=1 contributes to parity.

For primitive p^j-th xi write pi=xi-1, E_j=phi(p^j). As in #12, A(xi)-A(1)=p^e sum_(k=1..n) binom(n,k) pi^k/k. The term indexed by k of p-valuation c has valuation >=e+a-2c+k/E_j. This is uniquely minimized at k=p^j: the sequence p^c/E_j-2c has successive difference p^(c-j+1)-2, strictly negative below j and positive at and above j. At k=p^j equality follows from binom(n-1,p^j-1) being a unit, by the product (n-i)/i with 1<=i<p^j. The unique minimum gives v_p(A(xi)-A(1))=h+2(a-j)+p/(p-1), nonintegral. Since t is integral there is no cancellation. The identity-layer norm valuation is

    min(E_j*t, E_j*(h+2(a-j))+p^j).

The first branch is even, the second odd, and the second applies precisely when t>=h+2(a-j)+2. Hence exactly min(a,max(0,floor((t-h)/2))) layers have odd valuation. Finally disc(F_n)=(-1)^(n(n-1)/2)n p^(-e(n-1)) Res(G_n,A), with n-1 even. This proves the claimed parity.

## Eight unconditional leading-band cases

For each (p,b) below H_b(1) is nonzero and every irreducible nonzero-root factor of H_b whose roots have odd multiplicative order has even degree. (H_b/X is used in the computation.) Since d is odd, the theorem applies to every n with the indicated leading band and a=v_p(n) odd. In particular for n=1 mod4 the published alternating-group containment gives S_n. The examples are genuinely singular mod p, i.e. gcd(G_d,H_b) is not 1; they are not claimed to be previously unknown degree instances.

| p | b | d example (n=d*p) |
|---|---|---|
|13|8|105|
|13|11|4223457|
|17|7|2025|
|17|11|947709|
|17|12|59865|
|19|6|115|
|29|20|16905|
|29|21|5261432109129303008257629|

Each example yields all n=d*p^(2k+1), k>=0, since the leading band, the tame root orders and the identity unit condition persist. More generally the eight bands need no fixed d. Example: at p=13,b=8, H_b/X=5(X+2)(X+1)^2(X-5)^2(X^2-4X-4). The linear roots have even orders; the quadratic is irreducible and has odd-order roots (order 21). At p=19,b=6, H_b/X=-3(X^2-4X+1)(X^3+9X^2+8X+6), both factors irreducible; the cubic root norm is 13, a quadratic nonresidue, excluding odd order, whereas the quadratic roots have order 5.

Two conditional 11-adic additions: in b=5, H_b/X=-2(X-4)^2(X^2+X+1), so 5 not dividing d suffices, with t=0. Example d=63 (singular quadratic) gives all n=63*11^(2k+1). In b=10 all nonidentity factors are quadratic, so the parity formula applies for any d in this band, with the identity t evaluated separately. At d=111, h=1, 11 H_111(1)=858 mod 1331, valuation 1, where H_111 denotes the rational harmonic polynomial. In A(1), the indices divisible by 11^a give precisely this value; all other contributions and the constant have valuation at least h+1=2. Hence t=1 for every a>=1, proving nonsquareness for n=111*11^(2k+1).

## Stable harmonic criterion

For p>=5 and a>=3, B=p^h sum_(k=1..d)1/k, one has A(1)=B mod p^(h+3) in Z_p. Split into layers by v_p(index)=a-r. For r=1, the normalized sum over complete blocks of p is 0 mod p²: expand 1/(lp+s)=1/s-lp/s² mod p², use sum_(s=1..p-1)1/s²=0 mod p and sum 1/s=0 mod p² by pairing s and p-s. For r=2, the normalized sum over complete blocks of p² is 0 mod p by complete residue classes. All r>=3 and the constant contribute at valuation >=h+3. Thus if v_p(B)<=h+2, t=v_p(B). In the parity theorem, if v_p(B)<=h+1 then odd a witnesses; if v_p(B)=h+2 then even a>=4 witnesses instead. This latter criterion would cover square degrees d*p^(2k) whenever d is an odd square satisfying these hypotheses. Existence of suitable new square seeds with genuinely singular even orbits is not asserted. Exploratory search through d=s²<=10^6 for p in [5,59], h>=1, requiring v_p(B)=h+2 and nonempty even-degree-only singular gcd found none; this search is not needed for the theorem and is not a proof of nonexistence.

## Evidence and remaining obligations

Python 3.13.5, SymPy 1.14.0: `python3 Yamamura/Research/check_ramified_even_orbits.py`. The local replay of this script passed 148 factor audits for all odd primes <=31 and all bands, including factor reconstruction and Rabin irreducibility checks, eight strict band additions with actual singular roots in the stated examples, and 118 independent identity-layer Eisenstein-basis calculations (including deep identity controls). The latter use reduction modulo Phi_(p^j) followed by binomial shift and unique minimum valuation; they do not assume the Taylor formula. No full-degree resultant or full Galois group computation asserted for the eight examples.

Lean/lake unavailable; cache, standard unit tests and repository verifier NOT RUN. First formal goal: combine #15's local-norm decomposition with #12's identity Taylor lemma, then prove the floor/count formula and the finite-field factor certificates. Next commands:
    python3 Yamamura/Research/check_ramified_even_orbits.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining mathematical goal: eliminate odd-degree singular tame orbits or control their valuations, and find a degree-dependent witness for arbitrary odd squares. This parity method gives no witness when both the displayed parity is even and the normalized unit remains unchecked. It does not solve Yamamura's conjecture.