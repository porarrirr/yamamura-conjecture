# Make the large order factor private by pairing quadratic exponents

Refs #1 (exploration), #49/#78/#173 (weighted prime selection and density), #392 (actual ramified band unit), #452/#454 (moving side moduli). This is a different large-factor argument for ordinary square roots: **no private small factor, Kummer extension, restriction on the support of the side modulus, or GRH**. It improves the stated exceptional-count rate for square roots, but does not settle a prescribed degree.

## Statement (paper)

Fix 0<α,δ,η<1, D≥0 and a sufficiently small fixed c₀>0. Let T be large and exp((log T)^δ)≤H≤c₀T. Let B be any even integer 2≤B≤H^(1−η), and a any odd residue modulo B. Put K=floor((log H)^α). In [T,T+H], the number of integers s≡a mod B with fewer than floor(K/10) distinct nonsingular Band-2 witnesses for the actual discriminant at n=s² is
```
 O(H/B · exp(−cK)).
```
In a reduced class the corresponding prime input count is O(H/(φ(B)log H)·exp(−cK)). Witnesses may avoid divisors of any designated positive C≤H^D. In the prime case this is an upper bound on exceptions, not a lower bound on primes in a growing progression. Everything remains true for a fixed linear root s=f(t) with positive slope, conditional on the input t≡a mod B giving odd f(t); in the unit-input count a reduced t class is used. For higher-degree root polynomials the image of f need not contain enough square exponents, and this statement does not extend to them.

For ordinary odd square roots in fixed-ratio intervals it yields an unconditional stretched-exponential exceptional fraction exp(−c(log T)^α) for each fixed α<1, with α-dependent thresholds. Applying it to the root intervals of the third dyadic quarter gives the same conclusion there by a fixed number of shorter relative blocks, also for prime roots in fixed reduced progressions by the ordinary PNT in AP. Uniform existence at each remaining s is still open.

## 1. A uniform negative proportion on quadratic exponents

Let p be an odd prime and Q|p−1 an odd prime with Q>P^(3/5), p≤P. Let h generate the subgroup H_Q of order Q, and let u be any nonzero element of F_p. For v∈F_Q put
```
a(v) = χ_p(3(1+u h^v)).
```
All constants below are uniform in the baseline coset u H_Q. Let κ≥2 be the least quadratic nonresidue modulo Q. By [Burgess's least-nonresidue bound](https://doi.org/10.1112/S0025579300001157), κ≤Q^(4/25) for sufficiently large Q. In particular κ<p and x↦x^κ permutes H_Q.

Count v with both a(v)=a(κv)=−1. The two polynomials in x=h^v are 1+ux and 1+u x^κ; both are squarefree. Their product has at least one nonzero odd-multiplicity root in the algebraic closure: the linear factor can remove at most one of the κ distinct odd roots. Thus the two single sums and cross sum over H_Q have bounds O((κ+2)√p) by the multiplicative Weil bound with subgroup-character orthogonality. In each twist, the extra character is supported in the polynomial at zero, so it cannot cancel the odd exponent at a nonzero root. The same reasoning applies when u=±1. Expanding (1−a(v))(1−a(κv))/4 and correcting at most two zero locations and v=0 gives
```
# {v≠0 : a(v)=a(κv)=−1} ≥ Q/4−O((κ+2)√p)−3 .
```
The relative error is O(P^(−1/250)) because (3/5)(1−4/25)−1/2=1/250.

Exactly one of v,κv is a nonzero square modulo Q. Send each successful pair to that square exponent. Each resulting square exponent has at most two preimages (itself and its κ-inverse). Hence the fraction of s in F_Q^×, or in F_Q, for which a(s²)=−1 is ≥1/4−o(1) uniformly; in particular ≥1/5 for sufficiently large P. Excluding any one additional input residue still maintains that bound for large P, after leaving the o(1) margin. This is the private-coordinate replacement for the small-order Kummer step; it does not assume that the signs on square exponents are an uncorrelated sample.

## 2. Enough private large factors in a common band

Put e=ceil((64/η)K log(T²/2)/log H) and P=(T²/2)^(1/e). For a linear root use f(T)² instead. Every p in I=[(4/5)^(1/e)P,P] is in Band 2 for every input. Let W=|I|. Then P^K≤H^(η/64), log P≍(log H)^(1−α) and log e=O_{α,δ,η}(loglog P). Thus W≥P/(log P)^C for a fixed C, sufficient for the endpoint estimates below.

We reuse the log(p−1) weight argument of #49/#78/#173 with improved upper cutoff 3/5 and no AP side condition on p. PNT at the endpoints gives total weight (1+o(1))W. The prime powers q^j≤P^.49 contribute (.49+o(1))W by [Bombieri–Vinogradov](https://doi.org/10.1112/S0025579300005313) at the two endpoints, absorbing log weights using a sufficient logarithmic saving. Prime powers q^j>P^.49 with j≥2 contribute o(W) by the unrestricted bound P/q^j+1; splitting q at P^.245 gives O(P^.755 log²P). For P^.49<q≤P^.60, the [Montgomery–Vaughan interval bound](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=12) gives at most
```
(2 log(.51/.40)+o(1))W
```
by prime Mertens and partial summation of 2W log q/[(q−1)log(W/q)]. The total accounted fraction .49+2 log(.51/.40) is <.98 (use log(1+x)≤x−x²/2+x³/3 at x=11/40). A positive fraction ≫W/log P of primes thus has a Q>P^.60 in p−1. Its square exceeds p−1, so it is unique and to exponent one.

Discard those where Q∤ord_p(2): then ord_p(2)≤P^.40 and the primes divide ∏_(j≤P^.40)(2^j−1), giving O(P^.80) candidates, negligible. Also discard Q|B: there are O(log B/log P)=O(K) such Q and each eliminates at most P^.40+1 candidates. The optional p|C exclusion costs O(K). Finally select K primes with distinct Q_i, discarding after every choice the at most P^.40+1 candidates sharing Q_i. The cumulative loss O(K P^.40) is still negligible. Write ord_(p_i)(2)=Q_i b_i. As p_i−1≤P and at most one factor >P^.60 can occur, no Q_i divides a different b_j. Hence all Q_i are private without restrictions on ω(B) or its prime powers.

## 3. Pointwise conditioning, then count the exceptions

Set M₀=lcm(B,b₁,...,b_K) and M=M₀∏Q_i. Then M≤BP^K≤H^(1−η/2), and gcd(M₀,∏Q_i)=1. Condition on any t₀ modulo M₀ extending the side residue. This fixes each cofactor exponent and gives an arbitrary u_i for step 1. The private Q_i residues are independent and uniform under CRT, also when restricting to units for prime input. Every one of the K coordinates has witness probability at least 1/5 **on each baseline**. For a fixed linear f(t), the change of variable modulo Q_i is bijective for large P; the unit input condition at most deletes one residue. Thus the probability of fewer than floor(K/10) witnesses is O(exp(−cK)) by exponential Markov, with no exceptional-baseline union bound.

The actual Band-2 sign is χ_(p_i)(3(1+2^(s²))). Normalizing F_n and then canceling the rational square n allows p_i|s as in #392; the character −1 is sufficient, 0 never counts. Integer classes extending a mod B number M/B, each with at most H/M+1 inputs. Reduced classes number φ(M)/φ(B), each with O_η(H/(φ(M)log H)) primes by interval Brun–Titchmarsh. Input primes dividing M contribute at most O(log M), negligible against the stated bound when B≤H^(1−η). This proves the counts without moving-modulus prime distribution assumptions.

## Verification and remaining gap

Hosted exact V8 arithmetic: 275 actual order rows, 2,216 cosets, 686,160 negative-pair injection/domain checks and 119,392 conditioned sign pairs. At p=107, Q=53, u=−1, plain reflection modestly tempting from symmetry gives **zero** double-negative pairs; κ=2 gives 13 double-negative pairs and 26 negative square-root residues. This isolates why the nonsquare multiplier is needed. The rational prime-weight threshold and Burgess exponent margin were checked exactly. Arithmetic tests do not verify the analytic theorems.

Replay `node Yamamura/Research/check_large_order_quadratic_pair_sieve.js`. Lean 4.36.0 now compiles `Yamamura.Research.LargeOrderQuadraticPairSieve` with no `sorry`: kernel-checked reflection-control modular arithmetic, prime-selection constants, Burgess-margin arithmetic, CRT dimensions, and exact replay dimensions. The at-most-two-to-one negative-pair injection, subgroup character inequalities, Weil/Burgess inputs, CRT conditioning proof, analytic sieve estimates, and actual discriminant bridge remain unformalized. PASS hosted finite checker (275 rows, 2,216 cosets, 686,160 pair-domain checks, 119,392 conditioned CRT pairs); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First formal goal: the at-most-two-to-one map from double-negative pairs to negative square exponents, then the subgroup character inequality with explicitly stated analytic assumptions. This still leaves an exceptional set: it does not show that an individual s in that set admits a Band-2 witness or settle Yamamura.

## Lean verification status

`Yamamura.Research.LargeOrderQuadraticPairSieve` now compiles under Lean 4.36 and is kernel-checked: exact reflection-control arithmetic (order 53 modulo 107, nonsquare 52, and `107³ < 53⁵`), prime-selection and Burgess-margin constants, conditioned CRT dimensions, and replay dimensions. Registered as graph node `large-order-quadratic-pair-input`. Two-to-one negative-pair injection and multiplicative-character bounds remain unformalized.
