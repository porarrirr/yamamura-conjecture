# Global Smith cut energy and recursive divisor-block compression

Refs #1 (target/exploration; [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549495071)), #315/#323/#338/#340/#341/#342/#348/#365/#373/#376/#382/#386/#389/#390/#395. Primary role: mathematical research. Main base 00c744462ecc6345bdaab4d24841d3acf07b9029. Latest PR listing checked through #396. Credit #373 for the ramified Smith tensor identity and #382 for two-block relative depth polarization. The distinct contribution is the all-conductor maximum-cut/lcm compression, exact parity preservation and recursive divisibility for arbitrary partitions, not novelty on the local Smith identity or two-block polarization.

## 1. Actual integral collision data

Let n>1 be odd, D={d>1:d|n}, A=L F_n with L=lcm(1,...,n), and C_d=Z[zeta_d]/(A(zeta_d)). These are finite additive groups of order the actual positive norm R_d, not auxiliary factors. Nonvanishing follows from the harmonic integral representation at nonidentity roots (#341), or the mod-2 monomial reduction. Set Z_de=|C_d tensor_Z C_e|, now INCLUDING d=e. For d!=e this is the exact common-zero index of #373, dividing the synchronized index of #365; Z_dd is the same tensor construction with two independent copies of the same conductor.

For every prime p, write b_d(j)=dim_Fp(p^(j-1) C_d/p^j C_d) on the p-primary module. The finite abelian group decomposition gives v_p(R_d)=sum_j b_d(j) and v_p(Z_de)=sum_j b_d(j)b_e(j), also on the diagonal. This identity does not require p prime to n: each tensor of cyclic p-power groups has length the minimum of its two lengths. It is essential to use the exact common-zero tensor index, not the larger synchronized collision index in place of Z. Replacing Z with the latter need not preserve integrality of the following quotient.

## 2. Exact global compression theorem

For every nonempty subcollection B of D and S subset B, put T=B minus S. Define

    H_B = product_(d,e in B) Z_de,
    K_B(S) = product_(d in S, e in T) Z_de,
    L_B = lcm_(S subset B) K_B(S),
    E_B(S) = H_B / K_B(S)^4,
    E_B = H_B / L_B^4.

Empty cuts have weight 1. Every ordered pair appears once in H_B, while a cut product uses each undirected crossing pair once.

**Theorem.** All the E_B(S) and E_B are positive integers, with

    E_B = gcd_(S subset B) E_B(S),
    [E_B] = [E_B(S)] = [product_(d in B) R_d] in Q*/Q*^2.

In particular E_D is an exact global squareclass representative, including when all columns are even. For every p,

    v_p(E_B(S)) = sum_j (sum_(d in S) b_d(j) - sum_(e in T) b_e(j))^2,
    v_p(E_B) = min_(S subset B) v_p(E_B(S)).
    
Proof. The first identity follows by expanding the square of the difference and using the exact tensor lengths: the all-positive square loses four times the crossing inner product. It is nonnegative, so K_B(S)^4 divides H_B. Taking the maximum valuation over cuts shows L_B^4 divides H_B and proves the gcd and minimum identities. Reduce the sum of squares modulo 2: signs vanish and x^2=x mod 2, yielding sum_(d in B) v_p(R_d). Since every R_d and E_B is positive, agreement at all p is exact agreement of squareclasses. No independence assumption and no restriction on ramification, number of prime factors, or exponents is used. QED.

Equivalently, use edge weight w_de(p)=v_p(Z_de) on the complete conductor graph (zero edges are allowed). Then v_p(E_B)=v_p(H_B)-4 MaxCut(w(p)). The maximizing cut may depend on p; the lcm implements all those different choices simultaneously, without pretending that one cut is optimal for all p. In particular one can compute this integer with lcm, multiplication and exact division, without factoring R_d or the collision indices, though naively the number of cuts is exponential in |B| and the indices themselves may be very large.

Let o_B(p) be the number of Smith layers j where sum_(d in B) b_d(j) is odd. Each signed layer sum has that parity and its square is 0 or 1 modulo 4 accordingly. Thus

    v_p(E_B) >= o_B(p),    v_p(E_B) = o_B(p) mod 4.

The stronger congruence is independent of the choice of cut. The all-one odd valuation row occurs precisely when o_D(p) is odd, equivalently when v_p(E_D) is odd. This is an exact reformulation, not a proof that such a p exists.

## 3. Recursive compression along any divisor partition

For every partition B=B_1 disjoint union ... disjoint union B_t into nonempty sets,

    E_B divides product_i E_(B_i),
    (product_i E_(B_i)) / E_B is an integer square.

Proof. Fix p. In each block choose a signed Smith-profile sum u_i attaining its local minimum squared norm v_p(E_(B_i)); extend profiles with zero entries. Independent sign flips of the entire block are valid global cuts. Averaging the squared norm of sum_i epsilon_i u_i over all 2^t flips gives sum_i ||u_i||^2, since all off-diagonal expectations vanish. Some global cut therefore has squared norm at most sum_i v_p(E_(B_i)). The minimum gives the desired valuation inequality for every p, hence integer divisibility. Both sides have the same squareclass by Theorem 2 and the partition property, hence the quotient is an integer square. QED.

For singleton blocks this yields E_B | product_(d in B) Z_dd. For arbitrary nested partitions (prime-support cells, exponent rectangles, or complement cuts on the divisor lattice), the quotient between the product of block energies and the fully compressed energy is always a square. This is an unconditional global recursion for the actual norms; a bound on the magnitude or square gap of E_D would suffice for the original problem. It is not a monotonicity theorem relating R_d(n) to R_d(n') at smaller degrees: the harmonic polynomial must remain fixed throughout.

The all-even scenario is not excluded by this theorem: even the abstract one-layer profiles (2),(4) have every column even, yet compressed energy exponent 4 is positive and even. The profiles (1),(1) cancel completely, and (1),(1),(1) retain odd exponent 1. These are algebraic controls, not alleged actual harmonic examples.

## 4. Exact controls and verification

Executed hosted V8 checker: 10,000 four-column nonincreasing two-layer profiles, 160,000 cuts, checking polarization, mod-2 and mod-4 identities, max-cut compression, recursive divisibility and square quotients. Three actual full conductor-row controls:
- n=99,p=19 (not a hard square), and hard n=3579^2=12809241,p=19: leading harmonic band m=5, exact gcd of H_5 and X^n-1 over F_19 is (X-7)(X-17)=X^2+14X+5. The roots have orders 3 and 9, lifts 292 and 245 modulo 361. The normalized p^E F_n values are (190,95) and (76,342), respectively. Hence the only nonzero Smith profiles are b_3=b_9=(1); all-positive energy has valuation 4 while compressed energy has valuation 0. Credit #256 for the genuine hard collision; this is a full-row compression replay, not a new witness.
- Hard n=441,p=883: all 441st roots split, exactly one nonidentity root is singular (780, order 441), with lift 650668 and F_n value 736422 modulo 883^2. Thus b_441=(1), all others zero; compressed energy has valuation 1. Credit #234 for the known witness. No new degree coverage.

The checker verifies the full gcd or full split-root census and the nonzero first lift digit; normalization by L/p^E is a p-unit and does not change valuations. It does not compute enormous integer norms or global E_D for these degrees. An exploratory small-prime scan did not find a further strict odd-row example; not used as evidence.

Lean 4.36.0 now compiles `Yamamura.Research.GlobalSmithCutEnergy`: kernel-checked polarization, square parity, finite two-block averaging/minimum inequalities, exact hard compression dimensions, and replay dimensions. Smith tensor indices, weighted max-cut, lcm fourth-power compression, sign averaging over block partitions, finite-abelian-group structure, and cyclotomic resultant bridge remain unformalized. Local verification: PASS committed Node checker (10,000 profiles, 160,000 cuts, three full actual row controls including hard `n=3579^2` compression `4` to `0`); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. No formal promotion, no change to Target/Result/graph/STATUS/route/verifier.

First formal goal: compile GlobalSmithCutEnergy.lean, then formalize the Smith tensor identity (including self tensor), cut exponent calculation, lcm maximum and independent sign average. First mathematical goal: prove E_D is not square uniformly, e.g. a degree-dependent odd layer count or a square-gap bound on the compressed actual integer. The recursive divisibility and congruence alone do not exclude E_D square, including E_D=1 or the all-even case. #323/#338/#342 fixed/growing local escape barriers remain.

Replay:
    node Yamamura/Research/check_global_smith_cut_energy.js
    lake exe cache get
    lake env lean Yamamura/Research/GlobalSmithCutEnergy.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.GlobalSmithCutEnergy` now compiles under Lean 4.36 and is kernel-checked: cut polarization `(a+b)²=(a−b)²+4ab`, square parity, the two-block sign-averaging identity `Σ(a+b)²+Σ(a−b)²=2Σ(a²+b²)`, and the min-cut bound `min(Σ(a+b)²,Σ(a−b)²) ≤ Σ(a²+b²)` (the compressed block-energy divisibility core). Registered as graph node `global-smith-cut-input`. Smith tensors, lcm, and the mod-4 layer-count congruence remain unformalized.
