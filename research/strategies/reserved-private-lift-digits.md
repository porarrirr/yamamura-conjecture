# Reserve private Taylor digits inside dense moving side moduli

Refs #1 (exploration), #173 (short-window analytic sieve), #392 (actual ramified unit sign), #407 (local escape progressions), #452 (moving sparse side modulus). This extends #452 to moving moduli with unrestricted squarefree support, by using private **prime powers** rather than requiring the private primes to be absent from the side modulus.

## Statement

Fix a positive-leading nonconstant f∈Z[X] of degree d, constants A≥0, J∈Z_{≥0}, 0<δ,η<1, and sufficiently small fixed c₀>0. Let exp((log T)^δ)≤H≤c₀T. Uniformly take B even, 2≤B≤H^(1−η) and any residue a with f(a) odd, under the weaker side-modulus restriction
```
#{r prime : v_r(B)>J} ≤ (loglog H)^A.
```
In particular **any squarefree B** satisfying the size limit is allowed for J=1; no sparsity of the radical of B is necessary. The statement also allows nonunit a for integer inputs. Put
```
K=floor(loglog H / (10000(A+5)(2dJ+2) logloglog H)).
```
Among integers t∈[T,T+H] in that progression, the number with fewer than floor(K/(32d)) distinct nonsingular Band-2 witnesses for n=f(t)^2 is O(H/B · exp(−c_d K)). Among prime t in a reduced progression, it is O(H/(φ(B)log H) · exp(−c_d K)). As in #452, the witness primes can further avoid the divisors of any designated C≤H^D for fixed D. No lower bound for primes in a growing progression is used or asserted. Neither relative density estimate settles a prescribed integer.

## 1. First nonconstant digit with a prescribed lower residue

Set g(X)=f(X)^2. For a candidate prime r not dividing the leading coefficient, let b=v_r(B)≤J and choose the least c≡a mod r^b (take c=0 when b=0). Write the exact polynomial
```
g(c+r^b Y)=g(c)+∑_(j≥1) u_j Y^j.
λ = min_(j≥1) v_r(u_j),      R=λ+1.
```
The u_j are integers; r^(bj) divides u_j, and the highest has valuation exactly 2db. Thus b≤λ≤2db and b<R≤2dJ+1. Now
```
g(c+r^b y) = g(c)+r^λ V(y) mod r^R ,
V(Y)=∑_(j≥1)(u_j/r^λ)Y^j mod r
```
with V a nonconstant polynomial of degree at most 2d. This does not assume a nonvanishing first derivative or a unit lower residue. For example if g=t² and c=0, then R=2b+1, so freeing only the next digit of the *exponent* would have frozen it. When g=(t−c)^(2d) the upper depth bound is actually attained.

In all lifts t mod r^R extending c mod r^b, y mod r is uniform. For prime-parameter progressions with gcd(a,B)=1, all these y remain allowed when b>0; when b=0 we have R=1 and restrict y to F_r^×. In either case the private exponent image V_i in Z/r^R has at least (r−1)/(2d) elements by the polynomial root bound. This holds uniformly for varying residues.

## 2. Put the whole private power into the actual order

Choose K primes r_i in [K^(A+3),2K^(A+3)] away from the exceptional high-multiplicity set and leading coefficient of f, as in #452. Use r_i^(R_i+1) rather than r_i² in m, and prescribe
```
p_i≡1+r_i^(R_i) mod r_i^(R_i+1),
p_i≡2 mod r_j^(R_j+1) for j≠i.
```
With the larger constant in K, m≤(log Z)^.01 as in #452: log m≤(2dJ+2) K log(2K^(A+3)) and loglog Z∼loglog H. Each p_i is in the same prime window of #452, where Z^K≤H^(η/64). The Kummer filter is **still degree r_i**, not degree r_i^R_i. Indeed v_(r_i)(p_i−1)=R_i; the condition 2^((p_i−1)/r_i)≠1 then forces the full r_i^R_i to divide ord_(p_i)(2). The splitting field Q(ζ_m,2^(1/r_i)) has the same degree and discriminant bounds used in #173/#452, since only m changes within its previous bound. The prime progression counts, large-factor mass estimate, and effective Chebotarev step therefore have the same uniform errors.

Choose the same large order prime Q_i>Z^.55, and still exclude Q_i|B. There are at most O_η(K) such possible Q because of the size of B, costing only O_η(K Z^.45) possible p_i; the optional p_i|C exclusion costs O(K). Consequently we retain distinct primes with
```
ord_(p_i)(2)=r_i^(R_i) Q_i b_i,
gcd(r_i,Q_i b_i)=gcd(Q_i,b_i)=1,
r_j∤ord_(p_i)(2) for j≠i.
```
No new analytic theorem is assumed here beyond the prime-selection bounds in #173/#452; the obligations are to verify their hypotheses with the new m and prescribed residues, as above. No independence assumption on the Q_i is made.

## 3. CRT conditioning with lower digits already fixed

Strip the known private parts from the side modulus:
```
B' = B / ∏r_i^(v_(r_i)(B)),
M₀=lcm(B', {Q_i b_i}),       M=M₀ ∏r_i^(R_i).
```
Then gcd(M₀,∏r_i)=1, B|M and M≤B∏ord_(p_i)(2)≤BZ^K≤H^(1−η/2). The class t≡a mod B is the product of a baseline class t₀ mod M₀ extending a mod B' and independent private lift sets t_i mod r_i^R_i extending a mod r_i^b. For reduced prime classes take unit subsets in this same product. This reparametrization is necessary; applying CRT to B directly and pretending its private primary parts are coprime would be incorrect.

For one i, after also fixing the baseline modulo b_i, its Q_i projection remains uniform or uniform among units. Its contribution c_i to the exponentiated seed has fibres of size at most 2d because g has degree 2d. The private contribution ranges through g_i^v for v∈V_i, where now g_i has exact order r_i^R_i. These elements are **distinct**, which is the only private-coordinate property the moment argument requires. With moment order 2K, the bad baseline fraction before the bounded-fibre correction is at most
```
 (8K/|V_i|)^K + 4^K(4K+2)(sqrt(p_i)+1)/Q_i .
```
This is the same squarefree-linear-factor Weil calculation as #173/#452. A union bound after the correction gives O(exp(−cK)), since |V_i|≫K^(A+3) and Q_i>Z^.55. On a good baseline there are at least |V_i|/8 negative signs, yielding probability at least 1/(16d) on each private lift set (y mod r is uniform). Independence and exponential Markov give the claimed threshold. The square factor n=f(t)^2 cancels over Q in the true normalized resultant, so this character test also works when p_i|f(t), as in #392.

Finally the count of residue classes above a mod B is still M/B or φ(M)/φ(B) respectively. The same interval bound as in #452 gives the integer estimate and the prime estimate via Brun–Titchmarsh; primes dividing M are negligible. This uses no equidistribution in prime progressions of growing modulus.

## Controls and boundary

Hosted V8: 92,400 direct Taylor evaluations, 1,750 image rows, including 200 saturated depth cases; four certified actual orders; 18 conditioned lift baselines and 3,210 direct CRT sign pairs including nonunit lower residues. The tests check the local arithmetic and lift independence, not the analytic estimates. Replay `node Yamamura/Research/check_reserved_private_lift_digits.js`.

Lean 4.36.0 now contains `Yamamura.Research.ReservedPrivateLiftDigits`: kernel-reduced exact certificates for the four full reserved orders, deep nonunit/saturated Taylor dimensions, and replay dimensions. The bounded nonconstant digit theorem, polynomial image theorem, conditioned lift-factorization lemma, moment/Weil estimate, CRT sign independence, and density/counting bridges remain unformalized. Local verification: PASS hosted V8 checker (92,400 direct Taylor evaluations, 1,750 image rows, 200 saturated cases, four exact orders, 18 conditioned baselines, 3,210 CRT sign pairs); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: prove the bounded nonconstant digit and polynomial image theorem, followed by the conditioned lift-factorization lemma. This enlarges the controlled class of moving residue runs (notably dense squarefree side moduli), but arbitrary high-multiplicity moduli and isolated exceptional degrees remain open. No Target/Result/graph/route changes.

## Lean verification status

`Yamamura.Research.ReservedPrivateLiftDigits` now compiles under Lean 4.36 and is kernel-checked: exact full-order certificates modulo 37, 401, 757, and 7001 with proper-divisor noncollapse, deep Taylor dimensions, and replay dimensions. Registered as graph node `reserved-private-lift-input`. Bounded first nonconstant Taylor digit and lift-fibre cardinality remain unformalized.
