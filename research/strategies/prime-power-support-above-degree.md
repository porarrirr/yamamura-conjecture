# Primitive support above the degree for prime-power truncations

Refs #1 (graph node target, exploration), #53, #62, #64. Primary role: refutation research with a structural reduction. Candidate prose proof, not Lean verified. Fixed target, graph and route unchanged.

## Exact claim

Let n=q^a, q odd prime, a>=2, and p>n prime. If p divides the numerator of Res(Phi_n,F_n) in lowest terms, then

    v_q(p^f-1) > a/2,  f=ord_q(p).

Equivalently p^(q-1)=1 modulo q^(floor(a/2)+1), since f divides q-1 and the multiplier (q-1)/f is prime to q. This extends the explicitly p<=n restriction in #53 to p>n by a different coefficient argument. For a=2 and q-1 a power of two, an odd valuation of the primitive norm above n can occur only at p=1 mod q^2: the residue degrees are even if f is even, and otherwise f=1.

More general lemma: suppose p>n, z is a nonidentity nth root in an algebraic closure of F_p, K is a finite subfield containing u=z^D != 1, [K(z):K]=D, and D divides n. If D^2>=n, F_n(z) cannot vanish.

## Proof candidate

Put h=n/D. Write F_n(z) in the basis 1,z,...,z^(D-1). For each r=1,...,D-1, its coefficient is

    R(r)=sum_{j=0}^{h-1} u^j/(r+jD).

Since u^h=1 and u!=1, sum u^j=0. The numerator

    N(T)=sum_{j=0}^{h-1} u^j prod_{0<=l<h, l!=j}(T+lD)

has degree at most h-2 by cancellation of the highest coefficient. It is nonzero: N(0)=D^(h-1)(h-1)!, a nonzero element since p>n. All denominators at r=1,...,D-1 are nonzero. Vanishing of F_n(z) would force N to have D-1 distinct roots, hence D-1<=h-2, or D<h, contradicting D^2>=n.

For n=q^a, f=ord_q(p), b=v_q(p^f-1). If b<=floor(a/2), LTE gives ord_{q^a}(p^f)=q^(a-b)=D. Take K=F_(p^f) and z primitive of order n. Then z^D has order q^b and lies in K, and [K(z):K]=D by the Frobenius orbit formula. The general lemma applies. As p>n the polynomial has p-integral coefficients, and vanishing of the resultant modulo p is equivalent to a common root. This proves the asserted necessary condition. The parity corollary uses the unramified decomposition into residue-degree-factors, each valuation multiplied by its residue degree; even residue degree gives even total valuation. All claims concern primitive norms, not total discriminants.

## Exact scoped refutation attempt

Tested the claim that an odd square prime-power degree can have a split prime with simultaneously singular primitive and lower-order critical values. Exhaustive C++ scan: q odd prime <=199, n=q^(2k)<=50000, 1<=k, p prime <=20,000,000 with p=1 mod n (necessarily p>n). 53 degrees, 375945 (n,p) pairs. Six lower-order singular pairs, zero primitive/lower collisions. This is NOT a proof of parity isolation; no non-split primes included in that scan.

For every split pair, aggregate coefficients mod X^(n/q)-1, evaluate every nonidentity lower-order root, and only if singular check every primitive root by direct Horner. Independently compare with finite-field polynomial gcd and evaluate lower roots at arbitrary integer representatives mod p^2. Because F'_n=G_n and G_n(r)=0 mod p, root lifting does not change F_n(r) mod p^2. All six have exactly one lower singular root, no primitive singular roots, and nonzero normalized residue:

|n|p|root|F_n(root)/p mod p|
|---:|---:|---:|---:|
|9|3137311|1876685|1090320|
|81|1783|976|105|
|729|2917|2669|397|
|25|751|80|249|
|169|92951|3289|20563|
|1849|3206167|2611508|1270586|

These are total valuation-one witnesses (the factor n in the discriminant is a p-unit); they are not new universal coverage. Independently test the support lemma on all primes n<p<1200 excluded by the criterion, n=9,81,25,49,121,169: 888 finite-field gcd checks, all coprime.

Replay:
    g++ -O3 -std=c++17 Yamamura/Research/prime_power_collision.cpp -o /tmp/ppscan
    /tmp/ppscan 20000000
    python3 Yamamura/Research/prime_power_collision_check.py

Local GCC 14.2.0, Python 3.13.5, SymPy 1.14.0; scan 25.02s, peak 4472 KiB. Lean/lake/elan unavailable, repository tests/cache/verifier NOT RUN. `PrimePowerSupport.lean` kernel-checks only the root-count and arithmetic reduction, not the rational numerator construction or finite-field bridge. Next formal goal: use those lemmas while proving the numerator degree bound using cancellation of leading coefficients and nonzero evaluation at zero; then formalize the Frobenius orbit and LTE. Next command: lake exe cache get; lake env lean Yamamura/Research/PrimePowerSupport.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.

Remaining mathematical obstacle: show a primitive or total norm has an odd valuation (or other global nonsquare certificate), and control possible lower-order cancellation at the remaining primes. The absence of collisions in a finite split scan is not an implication for arbitrary primes or degrees. No selected route changes.
