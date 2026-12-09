# Thirteen-adic square-degree witnesses and two-prime logarithmic density

Refs #1 (target, exploration), #2, #9, #13, #17, #25. Primary role: mathematical research. Candidate prose argument and exact finite-field computation; the cyclic mod-8 determinant inputs are Lean verified, while the norm-character and density arguments are not. No changes to target, graph or selected route.

## Claim

For odd s, write n=s² and D_n=disc(F_n). The logarithmic density (among odd positive s, with weights 1/s) of square degrees certified nonsquare by the dyadic criterion or the nonzero 13-adic unit criterion in leading digits 1,2,3,4,5,6,7,8,10,12 is

    1 - (log(7/6)/log(2)) (1 - beta)
    = approximately 0.8247066158570086,

where beta=sum_m (c_m/(M_m/2)) log((m+1)/m)/log(13), and the exact integer counts c_m,M_m are below. Consequently the upper logarithmic density of any remaining square-degree exceptions is at most 0.17529338414299148 (approximately). The individual dyadic and selected 13-adic criteria have logarithmic densities 0.777607578663552 and 0.211783463260209. The latter detects a further 0.047099037193457 of all odd square degrees inside the dyadic unresolved band. The same density holds if square degrees n are weighted by 1/sqrt(n), with cutoff n<=X². This is not a natural-density claim or a proof for every degree.

## 1. Exact local character criterion, including ramification

For n=s² odd and q=p^e<=n<pq, e>=1, put H_m=sum_{j=1}^m X^j/j in F_p[X], m=floor(n/q), and G_n=sum_{j=0}^{n-1} X^j. Since F'_n=G_n, the discriminant identity is D_n=n q^(-(n-1)) Res(G_n,qF_n), with positive sign (n=1 mod 4). The prefactor is a rational square. Coefficient reduction of qF_n gives H_m^q. Hence the reduction of the integral normalized resultant is Res(G_n,H_m)^q=Res(G_n,H_m). This does not require p not dividing n; the monic resultant identity works with multiplicities, so there is no omitted ramified case.

Factor H_m=c product f_i^{e_i} into monic irreducibles. By reciprocity (n-1 even), the leading coefficient contributes the square c^(n-1). In K_i=F_p[X]/f_i, write alpha=X mod f_i. The quadratic character of Norm_{K_i/F_p}(a) is the quadratic character of a in K_i, including zero: for a nonzero, raise the norm a^((p^d-1)/(p-1)) to (p-1)/2. Thus the character of the resultant is the product over i of chi_i(G_n(alpha))^{e_i}. In particular a zero is never interpreted as a nonsquare unit, even if the factor multiplicity is even.

At alpha=0 the value is 1. At alpha=1 it is n mod p, a square or zero. At other roots it is (alpha^{s²}-1)/(alpha-1), so its character depends only on s modulo the multiplicative order of alpha. The total character is periodic in s modulo M_m=lcm(2, all such orders, p if 1 is a root). A value -1 gives a genuine local nonsquare and hence rational nonsquare. A zero is unclassified (not evidence of a local square).

## 2. Finite exact enumeration for p=13

The replay factors the ten indicated H_m with SymPy, builds each finite field, enumerates all field squares (including zero), checks their number is (13^d+1)/2, iterates alpha until its exact multiplicative order, then enumerates odd residue classes of s. The largest field degree used is four, the largest period 15372. The columns are period, nonsquare, zero, square:

|m|M_m|c_m|zero|square|
|---:|---:|---:|---:|---:|
|1|2|0|0|1|
|2|12|2|0|4|
|3|6|0|1|2|
|4|1098|258|3|288|
|5|9520|2336|0|2424|
|6|14280|3152|0|3988|
|7|15372|2472|2562|2652|
|8|84|24|2|16|
|10|2196|408|6|684|
|12|4758|0|183|2196|

Leading digits 9 and 11 have larger irreducible factors and are not counted; they are not declared to have no witnesses. For a simple independent algebra check, H_2=X(X+2)/2, and Res(G_n,H_2) has the character of (2^n+1)/3. Odd s has s²=1 or 9 mod 12, with s divisible by 3 giving the latter. At these exponents the residues are 1 and 2 modulo 13 respectively; 2 is a nonresidue. This recovers c_2=2. For m=3, H_3 is a scalar times X(X+4)^2, hence no nonzero nonsquare character, independently of the table.

## 3. Dyadic check (independent derivation of #9)

For Q=2^k<=n<2Q, k>=3, let T be multiplication by X in (Z/8)[X]/(X^n-1). After extracting T^Q, QF_n(T)=T^Q(I+2U+4V), with U=T^(-Q/2) plus 3T^(Q/2) if n>=3Q/2; V consists of shifts by -3Q/4,-Q/4 and additionally Q/4,3Q/4 as n reaches 5Q/4,7Q/4 (coefficients modulo 2 suffice). T is an n-cycle of determinant 1. All shifts have trace zero. Modulo 8 the determinant expansion is 1+2tr U+4tr V+4 times the sum of size-two principal minors of U. The underlying principal-minor expansion, cyclic-shift trace/diagonal facts, and sparse cyclic quadratic coefficient formula are kernel-checked in `Yamamura.Research.Mod8DeterminantExpansion` and `Yamamura.Research.CyclicShift`; application to the quotient-ring multiplication operator remains unformalized. This sum is zero with one shift (no 2-cycles), and -3n with both shifts (exactly n pairs of opposite directed edges; no self loops or doubled individual shifts since Q<n). Thus the cyclic determinant is 1,1,5,5 modulo 8 in the four quarter-bands. Evaluation QF_n(1) is 3,7,5,1 respectively. By resultant multiplicativity for (X-1)G_n and division by these odd residues the normalized resultant is 3,7,1,5. The n q^{-(n-1)} prefactor is a square. The only unresolved dyadic band for odd squares is [3Q/2,7Q/4).

## 4. Logarithmic density, without multi-prime independence assumptions

Let t=log n=2 log s. The dyadic unresolved condition is t mod log 2 in [log(3/2),log(7/4)), of relative length a=log(7/6)/log 2. The base-13 band m is t mod log 13 in [log m,log(m+1)), of relative length b_m=log((m+1)/m)/log 13.

The continuous orbit (t/log 2,t/log 13) modulo 1 is equidistributed on the two-torus. Indeed for each nonzero integer pair (h,k), the exponential Fourier average tends to zero because h/log 2+k/log 13 is nonzero by unique factorization (2 and 13 multiplicatively independent). The conclusion for rectangles follows by approximation of indicators by trigonometric polynomials. Thus the fraction of continuous time in both specified bands is a b_m.

For each fixed even modulus M and odd class r mod M, the weighted sum over integers s in [L,U) in the class equals (1/M) log(U/L)+O(1/L), by comparing the arithmetic progression to the integral of 1/x (constant may depend on M). The intersection of two band sets on s is a union of intervals whose endpoints come from finitely many geometric sequences. Summing the endpoint errors over all intervals up to X is O(1), since the reciprocals of positive geometric endpoints form convergent series; truncation at X contributes O(1). Consequently restriction to any fixed odd residue class multiplies the continuous-time weight by 1/M, and normalization by the odd harmonic sum (1/2)log X+O(1) gives weight 2/M. This also establishes the single-band formula. No claim is made about three-prime joint independence.

For each selected m, the log density of its nonsquare classes within the dyadic unresolved band is a b_m c_m/(M_m/2). Bands are disjoint. Summing gives a beta new witnesses and exactly 1-a+a beta certified by this pair of criteria; any other prime or singular valuation may only add witnesses. This proves the displayed bound subject to the exact finite table. The continuous density calculation alone does not give individual witnesses for the residual degrees.

## 5. Replay and limitations

Run `python3 Yamamura/Research/thirteen_adic_density.py`. Python 3.13.5, SymPy 1.14.0, 4.91 s, peak RSS 139340 KB. Thirteen full-degree polynomial resultant computations for odd roots s=5,7,...,31 in selected bands agreed with the character table, independently of the finite-field square enumeration. Includes singular outcomes where present; no assertion of positive coverage for every s. Floating-point only evaluates the displayed logarithmic expression; the counts are exact. Lean/lake/elan absent; git ls-remote failed DNS, so cache, unit tests, verify.py and Lean checks NOT RUN. First unresolved formal goal: finite-field norm-character identity and factor-product formula with multiplicities, then certify the finite counts (prefer small independently checkable bands), and the analytic two-period lemma. The cyclic determinant algebra is already formalized, but not its multiplication-operator instantiation. Next commands in a Lean v4.36.0 checkout: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py.

Remaining mathematical goal: a degree-dependent witness or global nonsquare argument for every remaining square degree, not just density. Extend m=9,11 by computing character tables separately in each irreducible field and combining compatible residues via CRT, rather than enumerating the enormous lcm; zero resultants need a separate p-adic valuation analysis. Pairwise equidistribution is unconditional, but do not assume arbitrary finite sets of reciprocal logarithms are rationally independent. No complete proof or counterexample claimed.
