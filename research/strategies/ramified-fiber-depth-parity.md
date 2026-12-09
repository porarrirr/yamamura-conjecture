# Depth-sensitive ramified critical fibres and parity selection

Refs #1 (target, exploration; scope comment 7549200366), #202/#214/#248/#283/#354/#368/#371/#372. Primary role: mathematical research. No selected route or formal promotion. The delta below extends #372's fibre congruence to deeper evaluation and gives the exact first fractional valuation when a tame critical value is too deep.

## Statement

Let p be odd, n=s² odd, a=v_p(n), r=n/p^a, e=floor(log_p n), A=p^e F_n. Work in an unramified extension containing the r-th roots of unity and then adjoin the p^a-th roots. Normalize v(p)=1. For ζ in μ_r, ξ of exact order p^h, 1<=h<=a, put η=ζ^(p^(h-1)), q=η^p, π=ξ^(p^(h-1))-1, so v(π)=1/(p-1). Define
T_h(ζ)=e+a-2h+2 for ζ≠1 and e+a-2h+1 for ζ=1.
Then

    A(ζξ)-A(ζ) = p^T π (C + error), v(error)>0,

where the residue C is -r H_(p-1)(η)/(q-1) for ζ≠1, and -r for ζ=1. Here H_j(X)=sum_(i=1)^j X^i/i over F_p and the residue of η is understood. This includes C=0, in which case only the strict lower bound follows. In particular the difference has valuation at least T+1/(p-1), and equality if C≠0. For ζ≠1 the minimal T over h is e-a+2, improving the general precision e-a+1 in #372; for ζ=1 the extra fractional precision still improves the boundary case.

## Proof

Write j=p^k b, p∤b. Only k<h contributes to the difference, and its summand is p^(e-k) ζ^(p^k b)(ξ^(p^k b)-1)/b. For each unit residue b0 in [1,p^(h-k)], put B=p^(h-k), M=n/p^h=p^(a-h)r. Group b=b0+B i, 0<=i<M. Set Q=ζ^(p^h), so Q^M=1. The grouped denominator sum is

    S=Σ_(0<=i<M) Q^i/(b0+B i).

If ζ≠1, Q-1 is a unit. Put S_l=Σ Q^i i^l. We have S_0=0 and, for l>=1, shifting i by one gives
    (Q^(-1)-1) S_l = Σ_(j<l) binom(l,j) S_j - Q^(-1) M^l.
Induction gives S_l divisible by M in the unramified integer ring, and S_1=M/(Q-1). Expanding the reciprocal by its convergent geometric series yields
    S ≡ -B M/(b0² (Q-1)) mod p^(v_p(B)+v_p(M)+1).
Thus each k group has valuation at least e+a-2k + 1/(p^(h-k-1)(p-1)); for k<=h-2 this is strictly above T+1/(p-1). For k=h-1, B=p and b0=1,...,p-1. Divide the contribution by p^T π and reduce: (ξ^(p^(h-1)b0)-1)/π ≡ b0, so the claimed C follows by summation.

If ζ=1, S_0=M, S_1=M(M-1)/2. For l>=2, v_p(S_l)>=max(0,v_p(M)-1), by induction on v_p(M) using the p equal residue blocks of a complete p-power interval modulo p^(v_p(M)-1); M is a multiple of that interval. Hence S≡M/b0 mod p^(v_p(M)+1), also if v_p(M)=0. Now the bound per k is e-k+a-h + 1/(p^(h-k-1)(p-1)), and again k<h-1 is strictly higher than the stated threshold. For k=h-1 the divided coefficient is r Σ_(b0=1)^(p-1)1=-r. This proves the formula.

## Exact parity of the actual discriminant

Assume all tame A(ζ) are nonzero, as holds when F_n has no common root with G_n (the established separability/irreducibility route). Let c_ζ=v(A(ζ)), an integer. For a given h, if c_ζ<=T_h, every root in that fibre layer has valuation c_ζ; otherwise, provided C≠0, each has valuation T_h+1/(p-1), since the two valuations differ. For ζ≠1 with C=0 require c_ζ<=T_h for every h, or leave that layer unresolved. Equivalently, the extra hypothesis is only that each deep nonidentity tame orbit has H_(p-1)(η)≠0. This condition is independent of h, by Frobenius.

There are φ(p^h)=p^(h-1)(p-1) roots of exact order p^h. Their total contribution is even in the shallow case and odd in the deep case, since φ(p^h) T_h + p^(h-1) is odd. For each tame Frobenius orbit O of degree f, define N_O=#{h in [1,a]: c_O>T_h}. For the identity orbit define N_1 in the same way. The actual valuation parity is

    v_p(disc(F_n)) ≡ N_1 + Σ_(O≠{1}) f_O (c_O + N_O) mod 2.

Indeed the h=0 root occurs once per tame root except at 1, the higher layers are as above, and the discriminant prefactor n p^(-e(n-1)) has even valuation. This is a local formula, not a global comparison of rational cyclotomic factors. Even-degree tame orbits disappear from parity, even when their layers are deep (the displayed sufficient hypothesis can also be dropped for such orbits: over the unramified field, the product over primitive p^h roots belongs to that field and its valuation is an integer, identical over the f conjugates). For a nonidentity orbit the threshold is T_h=e+a-2h+2, so the count is computable directly from the displayed integer inequalities. The identity fibre is always handled, including deep singular values. For a=0 this reduces to the usual unramified orbit formula.

A private odd conductor row also follows when the identity and all other odd-degree tame orbit layer parities vanish and exactly one conductor (tame order d, ramified layer h or h=0) has an odd sum. Each individual layer contributes to the actual conductor d p^h. This criterion allows multiple shallow and deep singular orbits; it does not assert that such a row exists for every n.

## Remaining pointwise obligation

A concrete sufficient universal selector is: for each hard odd square n outside the verified finite range, find p<=n satisfying either (i) the nonsingular actual unit criterion of #202, or (ii) the depth conditions on odd-degree tame orbits above and odd displayed parity, or (iii) another verified local criterion such as an even-valuation nonsquare unit from #354/#372. This extends the arithmetic inputs of the selector to deeper ramified fibres, not a proof of its existence. A selector restricted to ramified primes or to odd valuations at small primes cannot be claimed: #248's n=49 and prime-square obstruction. Fixed prime sets and independent CRT progressions cannot give pointwise coverage. GRH not invoked; #283's conditional low-conductor block result is not a universal selector. No new solved hard degree is claimed.

## Verification and handoff

Independent Python checker directly sums every coefficient of A(ζξ)-A(ζ) in the cyclotomic quotient, then changes basis x=1+π_h and computes the valuation by the Eisenstein basis. Local Python/SymPy environment (checker uses only standard library): 56 actual split-tame evaluation differences, all with nonzero leading residue, including hard n=441. Tests cover h=1,2 and identity/nonidentity, not all extension-field or C=0 cases. The mathematical proof handles arbitrary unramified tame extension. Lean 4.36.0 now compiles `Yamamura.Research.RamifiedFiberDepthParity`: kernel-checked shallow/deep layer parity, even-orbit cancellation, exact hard critical-fibre dimensions, and replay dimensions. Twisted harmonic sums, cyclotomic quotients, Eisenstein basis valuation comparison, depth-sensitive leading fractional valuations, odd shell correction, zero-residue deep odd orbits, unramified extension bridges, and the actual discriminant parity formula remain unformalized. Local verification: PASS exact Python checker (56 actual split-tame critical-value differences, all 56 exact leading valuations and nonzero residues, including hard n=441); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 6376 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First remaining formal goal: formalize twisted-sum recurrence and the valuation comparison in an unramified extension. Next:
    python3 Yamamura/Research/check_ramified_fiber_depth.py
    lake exe cache get
    lake env lean Yamamura/Research/RamifiedFiberDepthParity.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No changes to Target/Result/graph/STATUS/workflow. Draft as required by AGENTS.md.

## Lean verification status

`Yamamura.Research.RamifiedFiberDepthParity` now compiles under Lean 4.36 and is kernel-checked: shallow layers contribute even parity `u(p−1)c%2=0`, deep layers odd `u(p−1)t+u ≡ 1 mod 2` for odd u, and even-degree orbits erase contributions. Registered as graph node `ramified-fiber-depth-input`. Twisted-sum recurrence, local valuation comparison, and the depth-sensitive discriminant parity formula remain unformalized.
