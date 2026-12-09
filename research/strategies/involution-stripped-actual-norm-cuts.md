# Involution stripping of actual norm ideals before global collision cuts

Refs #1 (scope comment https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550547921), #113/#118/#171/#193/#253/#254/#340/#341/#373/#376/#389/#391/#395/#396/#397/#402/#412/#415/#418/#420/#421/#422. Mathematical research, exploration. Credit #373 for actual tensor lengths, #397/#402 for Smith compression, #171/#193 for reciprocal-root analysis, and #113/#118 for even-degree orbit parity. The distinct result is an integral ideal operation on the actual inputs of all collision cuts, eliminating all even residue degrees and canceling pairs of odd residue degree, before tensor budgets are formed. No priority claim over all concurrent work.

## Theorem
Let n>1 be odd, A=L F_n, L=lcm(1,...,n), and O_d=Z[zeta_d] for d>1 dividing n. Let B>=1 and M=n B!; the initial ideal I_d=(A(zeta_d)):M^infinity removes precisely the primes over rational primes dividing M. Every remaining prime is unramified in O_d. This saturation is a finite ideal operation (stabilization, or a sufficiently large exponent bounded by the bit length of the original ideal norm). The ideal is nonzero since F_n is nonzero at every nonidentity nth root, by the integral representation in #396.

For every nonidentity involution sigma in Gal(Q(zeta_d)/Q) in any order, replace the current ideal I by
    I' = I (I+sigma(I))^(-1).
Here fractional ideal inversion and multiplication are exact Dedekind ideal operations; I' is integral and I subset I'. Let J_d be the final ideal and N_d=|O_d/J_d|.

At an unramified rational prime p not dividing M, write f=ord_d(p), and x_P=v_P(I) for primes P over p. The update replaces x_P by max(0,x_P-x_{sigma P}). If sigma P differs from P, the norm valuation removed from the two-element orbit is 2f min(x_P,x_{sigma P}). If sigma P=P, sigma belongs to the decomposition group, which at an unramified prime is cyclic of order f; hence f is even, and the norm valuation removed is f x_P, also even. Thus each update removes an integer square from the ideal norm, globally, and gives a quotient of the preceding additive module. In particular
    [N_d] = [ |O_d/I_d| ] in Q^*/Q^*2.
No prime factorization of the actual norm is required by the ideal definition.

If f is even, the decomposition group has an involution. The Galois group is abelian, so this involution fixes EVERY prime above p. Its update kills all remaining depths. If f is odd, no nonidentity involution fixes any prime over p. In the elementary 2-subgroup H=Gal(Q(zeta_d)/Q)[2], all nonidentity elements are processed; after a pair is made disjoint, later steps only decrease valuations. At most one prime in each H-orbit retains positive depth. Since d is odd, |H|=2^omega(d) by CRT on the prime powers of d. Thus at odd f the number of remaining prime ideals over p is at most phi(d)/(f*2^omega(d)), and their total norm valuation is at most phi(d)/2^omega(d) times the maximum initial depth. The ordering can change the ideal, but not its squareclass or any of these bounds.

## Global consequence for actual cuts
Set C'_d=O_d/J_d and Z'_(d,e)=|C'_d tensor_Z C'_e|. These are quotients of the original actual modules and tensor products; hence Z'_(d,e) divides the original #373 tensor index. The #397/#402 compression can equally be applied to these new modules. In particular all even-Frobenius support has been removed before the global compression or a collision budget is formed, including cases with nonzero even local valuations at p>B.

Suppose n is an odd square and all removed rational primes have even total valuation (in particular if all primes <=n are local squares and B=n). If the discriminant is square, the product of the N_d is square, since disc(F_n) has the squareclass of the positive actual critical product. For any partition S,T of the actual conductors, put K_S=sf(prod_(d in S) N_d), where sf means positive squarefree kernel. Then K_S=K_T. For every p|K_S there are d in S and e in T with odd norm valuation after stripping. Both have odd residue degree, and
    v_p(Z'_(d,e)) >= ord_d(p) ord_e(p)
by the actual tensor-layer identity. In particular K_S divides prod_(d in S,e in T) Z'_(d,e). Violation yields an actual odd-total-valuation prime outside M, and for B=n it yields p>n. All prior cut methods whose hypothesis is the exact odd norm support may use these smaller actual tensor budgets. The result does not replace the actual polynomial by an abstract support model. It is an exact squareclass-preserving reduction, not a proof that the residual squarefree kernel is nontrivial or that any cut must violate the budget. No dominance over a fully factored exact parity test is claimed.

## Strict actual control and new explicit degree certificate
Take s=944877, n=892792545129, p=103, e=5, m=77. n is in the third dyadic quarter and p does not divide n. The complete gcd of H_77 and X^n-1 over F_103 is
    (X-46)(X-56)(X-68) = X^3+36X^2+36X+35.
The first two roots have order 3, are inverse to one another, and lift to 3445 and 7163 modulo 103^2; the third has order 51 and lifts to 8720. Their actual values of p^e F_n modulo 103^2 are respectively 9785=95p, 6386=62p, 3296=32p. All three depths equal one. This is a complete row, not a selection of roots. The gcd uses the usual mod-p harmonic polynomial after Frobenius; because its coefficients lie in F_p, Frobenius permutes the zero set, and all other roots have valuation zero. The p-adic normalization L/p^e is a unit. Thus v_p(R_3)=2, v_p(R_51)=1, all others zero, and v_p(disc F_n)=3 modulo 2. The actual degree is nonsquare-discriminant; it is beyond the bounded root 61304 in #399, but we make no priority claim against other pending PRs.

For cutoff B=2 (and saturation at n), inversion removes both equal depths of conductor 3; the single depth of conductor 51 survives all involutions. The actual cross tensor valuation between 3 and 51 drops from 2 to 0, strictly improving the raw collision budget even with odd residue degrees. This is not a new above-degree witness: p=103<n. A separate known above-degree even-Frobenius control n=21,p=41,d=7 has v_p(R_7)=2 and is completely removed (credit #193). This latter n is not a hard square.

## Verification and remaining work
Executed local Python 3.13 / SymPy 1.14.0: 1000 deterministic involution profile tests, exact full modular gcd for the hard row, direct retained-denominator evaluation and independently grouped denominator evaluation mod p^2, and exact integer resultant for the above-degree control. The large degree was not handled by expanding the full polynomial or computing the entire norm: the discarded denominator strata are exactly zero modulo p^2. The complete row certificate proves the indicated degree, not a finite range or general selector. Exploratory searches for an above-degree hard-square strict control found none in the tested small windows; no negative theorem inferred.

Lean 4.36.0 now compiles `Yamamura.Research.InvolutionStrippedNorms`: kernel-checked pair-stripping/disjointness/even-weight arithmetic plus exact hard-control dimensions, above-degree control dimensions, and replay dimensions. Dedekind ideal factorization, Galois permutation, exact norm quotient, cyclotomic resultant evaluation, and tensor-index application remain unformalized. Local verification: PASS exact Python/SymPy checker (1,000 involution profile controls, complete finite-field gcd, two independent modular evaluations, exact above-degree integer resultant); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (18254 build jobs plus kernel replay and audit). First remaining formal goal: formalize ideal factorization, Galois permutation and exact norm quotient. First mathematical gap: force a violating cut, nontrivial residual odd support, or other witness for EVERY remaining hard n, including square residual norms. No universal selection or complete proof, no graph/Target/Result/STATUS/route/workflow/verifier change.

Replay:
    python3 Yamamura/Research/check_involution_stripped_norms.py
    lake exe cache get
    lake env lean Yamamura/Research/InvolutionStrippedNorms.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.InvolutionStrippedNorms` now compiles under Lean 4.36 and is kernel-checked: pair stripping arithmetic `(a−b)+(b−a)+2min(a,b) = a+b`, pair disjointness (one side vanishes), and even-Frobenius weight elimination `(f·a)%2 = 0` for even f. Registered as graph node `involution-stripped-norm-input`. Ideal norm quotients, the permutation argument, and number-field bridges remain unformalized.
