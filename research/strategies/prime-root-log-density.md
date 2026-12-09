# Prime-root families: uniform weighted density and finite-witness blocks

Role: mathematical research. Refs #1, #2, #4, #14, #23, #36, #41, #43. Node target, exploration. Proof candidate, not Lean-checked.

## Claim A

Fix h>=1, c>=1 with c=1 mod 4, M>=1 and gcd(a,M)=1. Let ell range over odd primes ell=a mod M, and n=c ell^(2h). For every fixed K>=1, let E_K consist of roots having fewer than K distinct local nonsquare witnesses (even if only the second-band witnesses below are counted). Then uniformly over U>=0, as L tends to infinity,

 sum_{exp U <= ell < exp(U+L), ell in E_K, ell=a mod M} (log ell)/ell
 / sum_{exp U <= ell < exp(U+L), ell=a mod M} (log ell)/ell -> 0.

Only fixed moduli are used, with no GRH. In particular E_K has relative harmonic density zero (weight 1/ell) among these primes, and there is a bounded multiplicative gap between prime roots with >=K witnesses. This does NOT settle individual prime roots or imply ordinary natural density one. Unlike #36/#43, the roots here form a set of zero density among integers; their theorem cannot imply this result.

### Local computation

For an odd prime p>3, p not dividing n, in the band 2q<=n<3q, q=p^e, e>=1, put G_n=1+X+...+X^(n-1). Since n=1 mod 4 the derivative identity and resultant definition give D_n=n q^(-(n-1)) Res(G_n,qF_n). In F_p, qF_n=(X+X^2/2)^q by coefficient reduction. As the resultant belongs to F_p and is multiplicative,
 R=Res(G_n,qF_n) = 2^(-(n-1)) G_n(-2)
                 = 2^(-(n-1)) (1-(-2)^n)/3 mod p.
Indeed H_2 roots are 0,-2, and the sign in exchanging resultants is even. The algebraic identity `Res(G,X+X²/2)=2^(-(n-1))G(-2)` is kernel-checked in `Yamamura.Research.QuadraticGeometricResultant`; coefficient reduction/instantiation is not. If R nonzero, the valuation of D_n is -e(n-1), even; its unit character is chi_p(n(1-(-2)^n)/3).

For every prime r=1 mod 4h, r not dividing cM, choose p_r=3 mod 4 dividing (2^r+1)/3. The latter is 3 mod 4 and not divisible by 3 (r>=5, LTE); hence such p_r exists, p_r>3. The order of -2 modulo p_r is r: it divides prime r and is not 1. Distinct r give distinct p_r. Discard finitely many p_r dividing c. Also p_r<2^r. For fixed r, discard ell=p_r and ell=r (finite).
On the r-1 nonzero classes t mod r the good set C_r of chi_p(c(1-(-2)^(c t^(2h)))/3)=-1 has exactly (r-1)/2 classes. To see this, choose u with u^(2h)=-1 mod r using cyclicity and 4h|r-1. Under t->ut the nontrivial odd-order element b=(-2)^(c t^(2h)) goes to b^(-1). The ratio (1-b^(-1))/(1-b)=-b^(-1) is a nonsquare since chi_p(-1)=-1 and b has odd order. Thus the signs pair exactly. The good prime classes have proportion 1/2 among *reduced* classes modulo r, not (r-1)/(2r).

### Moving windows, discrete to continuous

Use the fixed-modulus prime number theorem in arithmetic progressions in Chebyshev form: theta_{B,d}(x)=x/phi(B)+o_B(x) for reduced d. For any epsilon>0 and fixed B, choose X0 so that |theta_{B,d}(x)-x/phi(B)|<=epsilon x for all x>=X0 and all reduced d. Partial summation on a real interval [A,B') with A>=X0 gives
 sum_{A<=ell<B', ell=d mod B} (log ell)/ell
 = log(B'/A)/phi(B) + O(epsilon(2+log(B'/A))),
 with endpoint convention handled by left limits (or by adding O(log A/A+log B'/B')). This follows by integrating the error divided by x^2 and bounding the two endpoint terms.

In v=log ell coordinates the band indicator is the periodic indicator of
 (log c+2h v)/log p mod 1 in [log 2/log p,log 3/log p).
The finite initial cutoff e>=1 affects a bounded interval. For one or two fixed p's, the intersection with [U,U+L] is a union of O_{p,p',h}(L+1) intervals, uniformly U>=0, because all possible endpoints lie in two fixed arithmetic progressions in v. Split off v<log X0, whose contribution is bounded independently of U,L. Apply the preceding partial summation on each interval and add, giving discrepancy o(L), uniformly U>=0: for fixed epsilon the bound is O(epsilon(L+1))+O_{X0}(1), then let epsilon tend to zero. This proof needs no estimate for growing moduli.

CRT with gcd(r,M)=gcd(r',M)=1 shows that the reduced prime classes in the fixed progression have good fractions 1/2 and 1/4 for one or two r's. Apply the interval estimate with modulus Mr or Mrr' and sum over these finitely many reduced classes. The total mass of primes in the progression in a moving window is L/phi(M)+o(L), uniformly. Therefore for the normalized weighted prime measure, the first and pairwise second moments of the witness indicator I_r differ by o(1) from (1/2) times the continuous band fraction and (1/4) times the intersection fraction, uniformly.

The continuous band fraction converges uniformly in U to lambda_p=log(3/2)/log p. For a pair p!=p', 2h/log p and 2h/log p' are rationally independent (unique factorization). The integral of every nonconstant Fourier character over [U,U+L] divided by L is bounded in modulus by 2/(L times the absolute nonzero angular frequency), independently of U. Approximate interval rectangles from above and below by continuous functions and then trigonometric polynomials. Thus the intersection fraction converges uniformly to lambda_p lambda_p'. Only pairwise independence is needed.

### Second moment

For a fixed finite J of the retained r, let S=sum I_r and mu=sum alpha_r with alpha_r=lambda_p/2. Uniformly in U, E S=mu+o(1), Var S=sum alpha_r(1-alpha_r)+o(1)<=mu+o(1). For mu>K, Chebyshev bounds limsup_{L->infty} sup_U P(S<K) by mu/(mu-K)^2. The sum of alpha_r diverges since alpha_r>log(3/2)/(2 r log 2), and the reciprocals of primes r=1 mod 4h have divergent sum by the prime number theorem in AP and partial summation. Taking increasingly large but fixed J proves Claim A; the order of limits is essential. Since the denominator is uniformly asymptotic to L/phi(M), choosing L sufficiently large gives at least one qualifying prime root in every window, proving the gap statement.

For the harmonic-weight corollary set A_E(v)=sum_{ell<=exp v, ell in E_K} log(ell)/ell=o(v), by Claim A at U=0. Integration against 1/v (starting at log 3) gives sum_{ell<=exp V, ell in E_K}1/ell = A_E(V)/V + integral A_E(v)/v^2 dv + O(1)=o(log V). The total corresponding sum is asymptotic to log V/phi(M) by the same calculation. This proves relative harmonic density zero.

## Claim B: finite local-prime sets miss long prime-root blocks

Fix h>=1, M,a as above, and any finite set S of rational primes. There are arbitrarily large real intervals [A,B] of a fixed ratio B/A>1 such that EVERY odd prime ell=a mod M in the interval has D_(ell^(2h)) square in Q_p for every p in S union {ell}. The intervals contain unboundedly many consecutive primes of the progression. In particular the set escaping this fixed local test has positive upper relative *ordinary* natural density. This strengthens the obstruction #14 from infinitude for prime squares to blocks for every fixed prime even-power family. It does not contradict A (A uses unbounded witness sets).

Proof: take v0=log(13/8). For p=2 this lies strictly in the third dyadic quarter [log(3/2),log(7/4)); for every odd p it lies strictly inside the first leading-digit band [0,log 2). The simultaneous recurrence for the finite frequencies 1/log p, p in S union {2}, gives unbounded positive integers T_j with T_j/log p mod 1 arbitrarily close to 0 for every p. Pigeonhole proof: partition the unit cube into Q^d cubes; among Q^d+1 multiples of the frequency vector two share a cube. The differences approach 0 modulo 1; if the resulting differences stay bounded then a positive exact return exists, whose multiples give unbounded returns. Hence, for some fixed delta>0, all v in [T_j+v0-delta,T_j+v0+delta] have the desired phases for every p, for infinitely many unbounded T_j. Taking ell in [exp((T_j+v0-delta)/(2h)),exp((T_j+v0+delta)/(2h))] gives ratio exp(delta/h)>1. PNT in AP gives arbitrarily many progression primes in each interval and the relative fraction up to B tends to 1-exp(-delta/h)>0 along these endpoints. For large j, ell is odd and not in S.

For each odd p in S, the first band q<=n<2q gives qF_n mod p=X^q, whence R=1 mod p since G_n has constant term 1 and n odd. D_n has even valuation and unit character +1 as n is square. For p=ell itself, q=n, same monomial calculation gives valuation v_ell(n)-2h(n-1), even, and normalized unit 1. Thus it also supplies no witness.

Independent third dyadic quarter calculation (compatible with #4): write q=2^e, e>=3, and 3q/2<=n<7q/4. Work modulo 8 in the multiplication algebra (Z/8)[X]/G_n, with S the matrix of multiplication by X in the integral quotient. Modulo 8 only the indices k=j q/4, j=1,...,6 contribute; qF_n reduces to
 X^q+2X^(q/2)+6X^(3q/2)+4(X^(q/4)+X^(3q/4)+X^(5q/4)).
Factoring S^q, whose determinant is 1, leaves I+2B+4C, with B=S^(-q/2)+3S^(q/2), C=S^(-3q/4)+S^(-q/4)+S^(q/4). The trace of S^a is -1 unless n|a, then n-1, by the sum over nontrivial nth roots. All the listed nonzero exponents and +/-q are not multiples of n. Therefore tr B=-4, tr C=-3, tr B^2=6n-16; the second elementary symmetric coefficient e2(B)=((tr B)^2-tr B^2)/2=16-3n is odd. Expanding determinant by principal minors modulo 8 gives R=1+2tr B+4(tr C+e2(B))=1 mod 8, as n is odd. D_n=n q^(-(n-1)) R has even valuation and normalized unit 1 mod 8 because n is odd square. This proves the 2-adic square class. No simultaneous independence of three or more logarithmic frequencies is assumed.

## Verification and limitations

Python 3.13.5, SymPy 1.14.0: 360 exact complementary residue checks and 9 direct modular full-polynomial resultants, comparing actual qF_n with the reduced formula. A finite demonstration over odd prime roots <=100000 in four progressions counts witnesses from six explicit r's (not a complete search). Replay: python3 Yamamura/Research/prime_root_log_density.py. This does not verify analytic statements. Lean/lake unavailable; git ls-remote https://github.com/porarrirr/yamamura-conjecture HEAD failed DNS. Standard harness NOT RUN. First formal goal: for p not dividing n, q=p^e, 2q<=n<3q, derive coefficient reduction/instantiation of the now-formalized resultant identity; then finite-field sign pairing, weighted AP interval approximation and second moment. Run lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py in Lean v4.36.0 checkout. No graph changes, formal or linked claims. The crucial remaining issue is still pointwise witness existence or a different global nonsquare argument. Claim B shows no fixed finite auxiliary set plus the prime root can give pointwise coverage, even restricting to a fixed reduced progression.