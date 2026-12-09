# Frobenius-periodic shifted square degrees (proof candidate)

Primary role: mathematical research. Refs #1 (target), #2 (compressed local resultant), #18 (different, minus-shift exact criterion), #4 (dyadic bands). The initially advertised dyadic scope was dropped after discovering parallel work. No modification to the fixed target or route graph. The generic geometric Frobenius-resultant compression is Lean verified; the shifted transfer is not.

## General criterion

Let k>=2 and b>=1 be integers of opposite parity, m=k^2, and p>m be prime. Write H_m(X)=sum_{j=1}^m X^j/j, G_N(X)=sum_{j=0}^{N-1}X^j and R_N(m)=Res(G_N,H_m). Assume H_m(1) is nonzero modulo p. Put t=p^e, N=(kt+b)^2, N_0=(k+b)^2. Assume t>(2k+1)b and e is divisible by lcm(1,...,m-1). Then N≡1 mod 4, and

p^(2e(N-1)) disc(F_N) = N Res(G_N,p^(2e)F_N).

Moreover, reducing in F_p,

Res(G_N,p^(2e)F_N) ≡ R_N(m) ≡ m^{-(N-N_0)} R_{N_0}(m).

In particular, if R_{N_0}(m) has nonzero nonsquare reduction modulo p, disc(F_N) is not a rational square. In fact if the base residue is nonzero, the p-local square classes of the normalized resultant and R_{N_0}(m) coincide. This also works when p divides N: the rational factor N/p^(2e(N-1)) is itself a square.

Proof. The bound on t gives m≤N/t²<m+1≤p: indeed 2kb/t+b²/t²<1 since t>(2k+1)b. Thus p^(2e) is the largest p-power ≤N. Reducing p^(2e)F_N coefficientwise leaves exactly H_m(X^(p^(2e)))=H_m(X)^(p^(2e)) over F_p (the constant term vanishes). The resultant is compatible with reduction since G_N is monic; multiplicativity and Frobenius on F_p give the first congruence. The generic Frobenius factorization/resultant compression input is kernel-checked in `Yamamura.Research.FrobeniusResultantCompression`; the periodic root comparison remains unformalized. The derivative of F_N is G_N, and its leading coefficient is 1/N, so the usual resultant/discriminant identity gives the displayed rational equality (sign positive since N≡1 mod4).

Let c=1/m. Over an algebraic closure of F_p, count all roots α of H_m with multiplicity. Every root other than 0 is a root of H_m/X of degree m-1, hence belongs to F_(p^d) for some 1≤d≤m-1. Therefore α^(p^e)=α for each α. No separability assumption on H_m is needed. By hypothesis α≠1. For α≠0, α^N = α^((k+b)^2)=α^N_0 because α^(p^e)=α and N=k²p^(2e)+2kb p^e+b². For α=0 the two powers vanish (both exponents positive). Consequently G_N(α)=(α^N-1)/(α-1)=G_N0(α) for every root. Since N and N_0 are odd, reversing the resultant order has positive sign; the root product formula gives R_N(m)=c^(N-1) product G_N(α) and similarly for N_0. The factor c^(N-N_0) is a nonzero square, proving the second congruence.

If the reduced resultant is nonsquare, the p-integral rational resultant cannot be a rational square (the valuation of a hypothetical rational square root would be zero). Multiplication by the rational square N/p^(2e(N-1)) leaves its square class unchanged. The equivalent p-local statement for nonzero base residue uses the ordinary odd-prime unit square criterion. QED (mathematical candidate, not formalized).

The divisibility assumption can be weakened for a particular p: it suffices that e be a multiple of the degrees of all distinct irreducible factors of H_m/X over F_p.

## Explicit infinite families

Take k=2,b=1,m=4,N_0=9. For p≥7, H_4(1)=25/12 is nonzero, and e positive divisible by 6 suffices. Direct rational calculation:

R_9(4)=203832571/429981696 = (73*103*27109)/(2^16*3^8).

For an independently reproducible exact evaluation, write H_4=X P/4 where P=X³+(4/3)X²+2X+4. Multiplication by G_9 on Q[X]/(P) in basis (1,X,X²) has matrix (rows)
[1231/243, 7028/729, 140188/2187]
[-4675/243, 7207/729, 91178/2187]
[-1757/729, -35047/2187, 205051/6561].
Its determinant is 203832571/6561; multiply by 4^(-8), since G_9(0)=1.

Thus for each prime p≥7 with Legendre(203832571,p)=-1 and each e>0 divisible by 6, N=(2p^e+1)^2 has nonsquare discriminant. Examples p=7,11,13,29,37,47,53,67,89,97. This is different from #18's N=(2p^e-1)^2 with m=3. The qualifying primes have relative density 1/2 by the prime number theorem in arithmetic progressions for the nonprincipal quadratic character of the squarefree numerator (finite exclusions irrelevant).

For every fixed qualifying p, infinitely many e=6j give N in the hard dyadic third band [3Q/2,7Q/4), Q the largest power of 2 ≤N: log2(N)=2+12j log2(p)+o(1), and 12 log2(p) is irrational. Irrational rotation is dense and visits the open interval (log2(3/2),log2(7/4)) infinitely often, even after restricting to a smaller interior interval to accommodate the o(1) term. Therefore the family genuinely extends the dyadic exclusion, rather than merely certifying degrees already excluded by it.

## Validation and handoff

Replay: python3 Yamamura/Research/frobenius_periodic_square.py (Python 3, SymPy 1.14.0). Exact rational resultant and factorization, 198 periodic congruences (p primes in [7,100), b=1,3,5, e=6,12,18), 30 predicted nonsquare b=1 cases, two full-degree normalized resultant comparisons (p=7,11, e=1), and one general m=9 comparison (p=11,k=3,b=2,e=840). All passed. Runtime 7.58s, peak RSS 130348 KiB in the tested environment. The initial larger full-degree SymPy run hit the execution timeout; the committed script explicitly uses a reduced direct comparison scope. No exhaustive coverage of square degrees claimed.

Lean/lake/elan not installed locally; standard build and verifier not run. The generic compression step is now formalized. First remaining formal obligation: for a finite field and a polynomial H with nonzero constant after removing X, prove every root α of H is fixed by Frobenius^e when e is divisible by each possible irreducible factor degree; then link rootwise geometric-sum identity to the resultant identity. Next commands on a Lean v4.36.0 checkout: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Formalizing the small rational matrix determinant provides a separate bounded prerequisite.

Remaining obstacle: this covers shifted prime-power families only, not arbitrary squares. The reduction suggests looking for degree-dependent primes for which the exponent in the residue fields collapses to a bounded base degree, but no theorem guaranteeing such a prime for every square is established. Avoid claiming uniform fixed-prime coverage, in view of the existing obstruction candidates.
