# Shortened-code capacity for locally invisible actual norm squareclasses

Refs #1 (target/exploration; [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550726375)), #234/#373/#395/#396/#397/#404/#411/#412/#415/#423/#424/#425/#427/#428. Base 00c744462ecc6345bdaab4d24841d3acf07b9029. Latest PR metadata reviewed through #431. Mathematical research. Credit #404 for the elementary and Burgess height bounds, #411 for half-fibre mass and signature rank, #415 for witness rank bounds, #423/#424 for weighted cut mass, #425 for joint invisible height, and #427 for quotient filtering. The distinct paper delta is the shortened binary support-code capacity and Griesmer minimum-distance constraint for actual locally invisible norm combinations. No priority claim on standard coding theory, squareclass arithmetic, or earlier bounds.

## 1. Actual setup

Fix an odd square n=s^2>1, L=lcm(1,...,n), A=L F_n, D={d>1:d|n}, and R_d=Res(Phi_d,A)>0. These are the actual harmonic norms; A mod 2 is a nonzero monomial so they are odd. The exact rational discriminant has the squareclass of prod_D R_d since n and L^(n-1) are squares and n=1 mod 8. The norm-product argument below also works for odd nonsquare degrees as an arithmetic control, not as a hard-square endpoint.

For x in V=F_2^D put R(x)=prod_d R_d^(x_d) and K(x)=sf(R(x)), the unique positive squarefree kernel. Fix an integer B>=2 (the target case is B=n). Let U be any subspace of V on which every local squareclass of R(x) at every prime p<=B is trivial, including the 2-adic unit. This subspace may be defined using the exact tests of #396 and the actual Smith compression of #397/#402. Every K(x) for x in U is supported on primes >B.

The map kappa:U -> F_2^{primes>B}, x -> (v_p(R(x)) mod 2)_p, is linear with finite-dimensional image C. Let r=dim C; a certified lower bound r0<=r suffices below. In particular r need NOT be detected by the small-prime signatures, which vanish identically on U. It can be certified by independent normalized valuation/unit probes at any other primes, or exact squareclass rank data. Do not infer r>0 merely from dim U>0.

Write b_p=(v_p(R_d) mod 2)_d and t=all-one vector. Let W={p>B:b_p dot t=1}, the actual odd-total witness primes. Let l_d:U -> F_2 be the coordinate functional. Choose a sound finite superset E of primes p>B dividing some gcd(R_d,R_e) with d!=e and l_d!=l_e. Equivalently, the actual #397 cross tensor indices may be used. For B>=n the set can be reduced to pairs for which ord_d(p) and ord_e(p) are odd, since an odd unramified norm valuation is divisible by its odd residue degree. More generally E only needs to contain every even-total prime detected by U.

Every prime in the support of C lies in E union W. Indeed, if b_p dot x=1 for some x in U but b_p dot t=0, both the cut x_d=1 and its complement contain an odd-valuation conductor. They have different coordinate labels and their actual norms share p. This is the precise actual-norm link; it does not assume independence or replace any norm by an auxiliary cyclotomic seed.

## 2. A height floor for invisible codewords

For every nonzero c in C, K(c)>=H=(B+1)^2. Here K(c) is the product of the primes in its support.

For completeness, if 1<K<(B+1)^2 then K is prime, since all of its factors exceed B. Also K=1 mod 8 and (K/p)=1 at every odd prime p<=B. By quadratic reciprocity every integer 1,...,h=floor(sqrt(K))<=B, and -1, is a quadratic residue modulo K. Choose a nonresidue a mod K. The h+1 distinct circular residues 0,a,...,ha have a positive gap at most floor(K/(h+1))<=h. That gap is congruent to (i-j)a for some distinct 0<=i,j<=h, hence is a nonresidue, contradiction. Credit #404/#418 for this argument. One can substitute any stronger rigorously established uniform height floor H(B); in particular #404's asymptotic cubefree Burgess bound if its paper hypotheses and threshold are verified. No analytic theorem is required for the elementary bound.

## 3. Shortened-code theorem

For T subset E, list its primes in decreasing order p_1,...,p_m. If prod_T p < H set cap(T)=0. Otherwise let d_T be the least j such that prod_(i<=j) p_i >= H and define

    g(k,d) = sum_(i=0)^(k-1) ceil(d/2^i),
    cap(T) = max {0<=k<=m : g(k,d_T)<=m}.

Then the number of distinct genuine above-cutoff witnesses outside the eligible collision set satisfies

    |W minus E| >= max(0, r - |E minus T| - cap(T))           (1)

for EVERY T subset E. The maximum of the right-hand side is valid. In particular, a violation of r<=cap(E) forces a genuine odd-total prime p>B, even if all local tests at p<=B fail on the full product. For B=n this directly certifies an above-degree prime, without a prime distribution theorem.

Proof. Shorten C to C_T={c in C:supp(c) subset T}. Projection to the coordinates outside T has rank at most |E minus T|+|W minus E| by the support containment. Rank-nullity gives

    dim C_T >= r - |E minus T| - |W minus E|.

Every nonzero vector of C_T has support product >=H, so its Hamming weight is >=d_T. If prod_T p<H it must be zero. Otherwise apply the binary linear Griesmer bound: a code of dimension k, length m and minimum weight d satisfies m>=g(k,d). For a self-contained proof, choose a minimum-weight nonzero word v of weight delta>=d. Puncture the code on its support. The restriction to the complement has kernel exactly {0,v}, since any other nonzero supported word would have weight <delta (a binary word of weight delta with that support must equal v). The residual dimension is k-1. For any word u outside the kernel, wt(u)+wt(u+v)=delta+2 wt(u outside supp(v)), and each original weight is >=delta. Thus residual minimum weight is >=ceil(delta/2). Induction starting with k=1 gives m>=delta+sum_(i=0)^(k-2) ceil(ceil(delta/2)/2^i)=g(k,delta)>=g(k,d). Consequently dim C_T<=cap(T), proving (1). QED.

For a fixed cardinality m of T, take the m smallest eligible primes: the product of its j largest primes is no greater than the corresponding product for any other m-subset. Thus d_T is no smaller, cap(T) no larger, and |E minus T| is fixed. For the height-only capacity above, the optimal shortening bound requires only the |E|+1 sorted prefixes, not all subsets.

## 4. Product-only refinement and relation to the joint-height bounds

For any k-dimensional subspace C_T with k>0, multiplying K(c) over all its nonzero vectors gives

    (prod_(p active in C_T) p)^(2^(k-1)) >= H^(2^k-1).

Indeed every nonzero coordinate functional takes the value 1 on exactly half the vectors. This is the same half-fibre identity as #411, applied to the invisible rather than signature-injective space. Thus cap(T) can additionally require (prod_T p)^(2^(k-1))>=H^(2^k-1). For T=E one may replace prod_E p by any known divisible collision integer Q, for example the part supported above B of the lcm over different-label pairs of gcd(R_d,R_e), or of their actual tensor indices. If Q<H, (1) gives |W minus E|>=r without factoring Q. The stronger joint invisible height result of #425 can also be used to rule out dimension k for a given prod_T p, subject to its stated fixed-dimension and sufficiently-large-cutoff hypotheses; that analytic result is not independently reproved here.

The Griesmer condition retains integer distance information lost by the unweighted rank bound and by the real half-fibre averaging of Hamming weights. For example dimension 3 and minimum distance 5 require length at least 5+3+2=10, whereas simple averaging only requires ceil(7*5/4)=9. This is a comparison of finite coding inequalities, NOT an example of an actual harmonic norm family. The bound is not stronger than all exact factored signature tests (#395), or the full rank of the exact small-prime signature matrix on a factored T. Its usefulness is a height/prime-budget relaxation, especially when detailed signatures of eligible primes are not available.

## 5. Independent exact arithmetic controls

Python 3 / SymPy: 2,000 deterministic finite code and shortening checks; seven actual harmonic norms computed by independent integer Bareiss multiplication determinants in the cyclotomic quotient, with grouped coefficients and hand-written monic reduction, and compared with SymPy's reduced resultants. These are independent of the paper proof.

* Hard n=49, B=7: both R_7,R_49 are local squares at 2,3,5,7. The Euler residues at probes 19 and 23 are respectively (1,18) and (22,1), so the actual invisible space on the two conductors has rank two. gcd(R_7,R_49)=1. Formula (1) gives at least two distinct odd-total primes >7; this is an already known degree and the conclusion overlaps earlier rank results.
* Odd nonsquare degree n=99, B=7: take x selecting conductors 9,11,33, complement 3,99. The actual block product is 1 mod 8, a unit square at 3,5,7, but has residue 8 mod 11 and negative character. Hence its invisible rank is one. The exact complementary gcd is 19, so E={19}, while H=64. cap(E)=0. The count-only inequality r-|E| gives zero, but (1) forces a prime >7 outside E. Independent direct evaluation gives v_13(prod_D R_d)=1. This is a strict comparison with the raw rank/count relaxation on actual norms, NOT a new hard-square degree or a strict comparison against all exact character filters. A full n=441 resultant experiment timed out on the largest conductor and is not used as evidence.

## 6. Status and unresolved universal obligation

No universal existence proof was obtained. The precise missing step for B=n is to prove for every remaining hard n that some actual locally invisible subspace has positive global squareclass rank exceeding the shortened collision capacity (or find another actual obstruction). A nontrivial local-invisible *coordinate* subspace need not have nontrivial image C; all-even actual norm kernels can make r=0. Even for r>0 the genuine above-degree collision set may be too large. No new hard degree beyond prior finite coverage, no closure of a proof-graph obligation, no claim that these inequalities solve the final problem. The result is a stronger finite obstruction, not a universal selection theorem.

Lean 4.36.0 now compiles `Yamamura.Research.InvisibleShortenedCode`: kernel-checked rank-deficit, residual half-distance, strict-distance arithmetic, exact control dimensions, and replay dimensions. Binary code shortening, Griesmer induction, actual cyclotomic support inclusion, height bounds, and local-field bridges remain unformalized. The checker now has a Python-3.9-compatible popcount helper; local verification: PASS exact Python/SymPy checker (2,000 finite code/shortening checks, seven independent actual norms, `n=49` and strict `n=99` controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (18254 build jobs plus kernel replay and audit). First remaining formal goal: formalize the binary code shortening and Griesmer induction, then the actual cyclotomic support inclusion. No sorry or custom axiom introduced in the candidate. Draft per AGENTS.md. Fixed Target/Result/graph/STATUS/route/workflow/verifier unchanged.

Replay:

    python3 Yamamura/Research/check_invisible_shortened_code.py
    lake exe cache get
    lake env lean Yamamura/Research/InvisibleShortenedCode.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.InvisibleShortenedCode` now compiles under Lean 4.36 and is kernel-checked: witness count from shortening `r − (cap+missing) ≤ w`, residual half-distance `(d+1)/2 ≤ b` (the Griesmer shortening arithmetic), and strict distance examples. Registered as graph node `invisible-shortened-code-input`. Binary shortening, Griesmer induction, and actual norm support bridges remain unformalized.
