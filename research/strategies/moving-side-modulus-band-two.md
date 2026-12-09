# Band-two witnesses conditioned on growing sparse side moduli

Refs #1 (exploration), #49/#60/#61/#173 (fixed side-modulus density and short windows), #392 (cancel the rational square in ramified degrees), #407 (small-prime escapes), #445/#448 (selector limits and exact finite tests). Initial fixed-modulus idea is subsumed by #173. The claim here is uniformity in a **moving side modulus**, with explicitly stated size and prime-support hypotheses; it does not choose a witness for an individual exceptional degree.

## Statement (paper)

Fix a positive-leading nonconstant f∈Z[X] of degree d, constants A≥0, 0<δ,η<1, and a sufficiently small fixed c₀>0. Uniformly take parameters T large and exp((log T)^δ)≤H≤c₀T. Let B and a vary with T, with B even, 2≤B≤H^(1−η), ω(B)≤(loglog H)^A, and f(a) odd. Here ω counts distinct prime divisors. Put
```
K=floor(loglog H / (4000(A+5)logloglog H)).
```
For integers t∈[T,T+H] with t≡a mod B, the exceptional count with fewer than floor(K/(32d)) distinct odd nonsingular Band-2 witnesses at degree n=f(t)² is
```
 O(H/B · exp(−c_d K)).
```
For prime inputs t with gcd(a,B)=1 the corresponding count is
```
 O(H/(φ(B) log H) · exp(−c_d K)).
```
All constants are uniform in B,a under these conditions. Witnesses may additionally avoid prime divisors of any designated integer 1≤C≤H^D for fixed D. No lower bound for prime counts in a varying class is asserted. In particular every such **integer** side cylinder has successful inputs eventually. This includes 11-adic cylinders within an admissible parity class (B=2·11^u) with u growing up to the size constraint, not only cylinders for a fixed u. It does not assert that the entire cylinder has a common witness, or that all its inputs are certified.

## Setup and the new prime-selection filter

Let n₀=f(T)² and e=ceil((64/η)K log(n₀/2)/log H), Z=(n₀/2)^(1/e). The p-window [Z·(4/5)^(1/e),Z] lies in Band 2 for all t in our input window, since p^e lies between .4 n₀ and .5 n₀ and f(t)² between n₀ and 1.1 n₀. Also Z^K≤H^(η/64), log Z is comparable to log H/K, and log e=O_δ(loglog Z). As in #173 the p-window length is at least Z/(log Z)^C₁ for a fixed C₁.

Choose K private primes r_i in [K^(A+3),2K^(A+3)] avoiding B and the leading coefficient of f. The number of primes there is ≫ K^(A+3)/log K ≫ (loglog H)^A+K by PNT, even after all exclusions. Put m=∏ r_i². By the chosen K, m≤(log Z)^.01 for sufficiently large T, and r_i=(log Z)^o(1). Impose p_i≡1+r_i mod r_i² and p_i≡2 mod r_j² for j≠i. The fixed analytic selection estimates of #173 §3 continue to apply with the larger private interval: the moduli m remain polylogarithmic with the same stated exponent; the Kummer fields have degree r_i φ(m)≤(log Z)^.02 and log discriminant ≤(log Z)^.03 because r_i=(log Z)^o(1). In detail, Siegel–Walfisz counts the class, then Bombieri–Vinogradov and the [interval Brun–Titchmarsh upper bound](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=12) account for log(p−1) weight from prime powers ≤Z^.49 and primes up to Z^.55. The weights are at most (.49+o(1))W and (2 log(.51/.45)+o(1))W, respectively, where W is window length divided by φ(m); higher prime powers have negligible total. This leaves a positive proportion with a unique prime Q>Z^.55 in p−1. Those without Q in ord_p(2) are contained in divisors of ∏_(j≤Z^.45)(2^j−1), a negligible O(Z^.90) set. The [effective Chebotarev input used in #173](https://arxiv.org/pdf/1803.02823) for the singleton Kummer lift removes at most (2+o(1))/r_i of the class. The field and interval size estimates above ensure its error tends to zero uniformly. No uniformity in a growing modulus B is taken from these analytic theorems: their AP modulus is m, independent of B except for the exclusions in choosing r_i.

The new filter is crucial: exclude p whose large order prime Q divides B. There are at most log B/(.55 log Z)=O_η(K) such Q, so the number of integers p≤Z with any of them dividing p−1 is O_η(K Z^.45), negligible versus the prime count in the selected class and window. Throwing away p|C costs another O_{η,D}(K), since each candidate has p comparable to Z. We can thus retain K distinct p_i with
```
ord_(p_i)(2)=r_i Q_i b_i,   Q_i>Z^.55,   Q_i∤B,
gcd(r_i,Q_i b_i)=gcd(Q_i,b_i)=1,
r_j∤ord_(p_i)(2) for j≠i.
```
Neither mutual distinctness nor independence of the Q_i is needed.

## Condition on the side progression before varying the private coordinates

Put M₀=lcm(B,{Q_i b_i}), M=M₀∏r_i. Then M≤BZ^K≤H^(1−η/2) and gcd(M₀,∏r_i)=1. First condition on a uniform class t₀ mod M₀ extending a mod B. For the prime-parameter claim restrict to units at every step. For one i, fix additionally t₀ modulo b_i. Since Q_i is coprime to both B and b_i, its reduction stays uniform in F_(Q_i), or in F_(Q_i)^× in the unit case. This remains true if Q_i occurs in other orders or to a higher power in M₀: the unit projection to F_(Q_i)^× is still uniform. The CRT exponent map expresses the character as χ_(p_i)(3(1+c_i g_i^v)), where g_i has order r_i, v=f(t_i)² modulo r_i, and c_i varies in a coset of the Q_i subgroup. The polynomial f(T)² has degree 2d and its leading coefficient is nonzero modulo Q_i and r_i. Thus each value of c_i arises from at most 2d residues mod Q_i. The set V_i of private exponents v has at least (r_i−1)/(2d) elements even after excluding t_i=0 for prime inputs.

Apply #173's two-sided moment inequality to S(c)=∑_(v∈V_i)χ_(p_i)(3(1+c g_i^v)). For moment order 2K on a Q_i coset and J=|V_i|, the fraction with |S|>J/2 is at most
```
 (8K/J)^K + 4^K(4K+2)(sqrt(p_i)+1)/Q_i.
```
Indeed all-even tuples in the expansion number at most (2K)^K J^K; other tuples have a nonzero odd-multiplicity linear root, so multiplicative-character orthogonality and the Weil bound apply as in #173. Multiplying by at most 4d for the conditioned Q_i projection, then taking the union bound over i, still gives O_f(exp(−cK)) bad baselines: J≫K^(A+3) and Q_i>Z^.55. On any remaining baseline, at least J/8 exponents are negative (at most one summand is zero), hence at least 1/(16d) of allowed t_i give a witness. The t_i are independent by CRT. The exponential Markov bound for the sum of these independent Bernoulli variables gives O(exp(−c_d K)) probability of fewer than floor(K/(32d)) successes. The actual sign criterion follows from the normalized Band-2 resultant after the rational factor f(t)² is removed; #392 covers p_i|f(t) as well. A zero never counts as a witness.

## Convert residue fractions to counts without a moving PNT

Among integer classes extending a mod B the exceptional fraction is O(exp(−c_d K)); their total number is M/B. Each contributes at most H/M+1, yielding the asserted integer count since M≤H^(1−η/2). For reduced prime classes the total is φ(M)/φ(B), by surjectivity of the projection of unit groups. The interval Brun–Titchmarsh upper bound in each exceptional class is O_η(H/(φ(M)log H)), since log(H/M)≥(η/2)log H. Multiplying establishes the prime count. At most O(log M) exceptional input primes divide M, negligible against H/(φ(B)log H)·exp(−c_d K) since B≤H^(1−η). No lower bound is used for primes in any moving modulus or short interval.

The exclusion Q_i∤B cannot be silently omitted from this proof: when Q_i|B the conditioned projection is a single fixed Q_i residue, so neither averaging nor the small exceptional-baseline estimate follows. This is why the new filtering step precedes the moment argument.

## Exact controls; boundary

Hosted V8 exact replay: 12,522 movable-baseline projection cells, 4,893 conditioned CRT baselines and 147,627 private-coordinate pairs, with degree-one, quadratic and cubic roots and odd-prime unit classes. The signs computed from the factorized coordinates agree with the direct polynomial exponent and full CRT reconstruction. The deliberate Q|B example has exactly one possible projected residue. These are finite arithmetic controls, not evidence substituted for the analytic input.

Replay `node Yamamura/Research/check_moving_side_modulus_band_two.js`. Lean 4.36.0 now contains `Yamamura.Research.MovingSideModulusBandTwo`: kernel-reduced exact order certificates modulo 2131 and 2213, private-coordinate factor data, frozen-projection control, and replay dimensions. Conditioned unit projection, polynomial fibre loss, moving-modulus analytic input, character-sum estimate, CRT independence, and residue-to-count conversion remain unformalized. Local verification: PASS hosted V8 checker (12,522 projection cells, 4,893 conditioned baselines, 147,627 private-coordinate pairs, one frozen projection); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: conditioned unit projection and loss bound, then instantiate the independently stated prime-window and character-sum hypotheses. A single prescribed hard integer can still be exceptional; the theorem has no pointwise implication at that integer. No Target/Result/graph/route changes.

## Lean verification status

`Yamamura.Research.MovingSideModulusBandTwo` now compiles under Lean 4.36 and is kernel-checked: exact order certificates modulo 2131 and 2213 with proper-divisor noncollapse, private coordinate factor data, and frozen-projection controls. Registered as graph node `moving-side-modulus-input`. Conditioned unit projection, residue-to-count loss, and analytic inputs remain unformalized.
