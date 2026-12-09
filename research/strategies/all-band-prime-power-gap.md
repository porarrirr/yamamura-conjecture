# Simultaneous two-sided prime-power gaps in every fixed band

Role: refutation research (target/exploration), #1, extending #87 and related #68/#93/#103. This is a proof candidate, not a refutation of Yamamura. No Target, graph or active-route edits. Lean/cache/repository tests/verifier NOT RUN (Lean/lake absent).

## Claim

For every fixed finite prime set S and integer M>=1, arbitrarily large odd squares n=s² have:

1. D_n=disc(F_n) a nonzero square in Q_p for every p in S union {2}.
2. For every prime p, every integer e>=1 and every 1<=m<=M,
   |n-m p^e| > c log(n) log_3(n)/log_4(n),
   for a positive constant c and all sufficiently large members of the constructed sequence.

Here log_j is the j-fold natural logarithm. This extends #87's one-sided near-half e=1 obstruction to both signs, every fixed finite collection of band multipliers and arbitrary exponents, including those growing with n. No assertion about primes far from these boundaries, or m growing arbitrarily with n, is made.

## 1. Cover signed offsets by prime divisors larger than M

Let x tend to infinity, z=floor(log(x)/10), A=log(log(x))/log(log(log(x))), Y=floor(x A). Work for x so large that z>M+2 and x<Y<x². For each odd prime M<q<=z prescribe s=1 mod q. For z<q<=x prescribe s=0 mod q. (Always prescribe s=1 mod 2 separately.) An offset k, 0<|k|<=Y, is covered by q if s²=k mod q.

An uncovered k has no prime divisor in (z,x]. Therefore |k| is either z-smooth or a*l for one prime l>x and 1<=a<=Y/x, with all factors of a <=z. This holds for both signs; we ignore the additional restrictions for smooth k.

By Rankin at exponent 1/2, there are at most sqrt(Y) product_{q<=z}(1-q^(-1/2))^(-1) = x^(1/2+o(1)) smooth positive offsets (twice that for signed ones).

For nonsmooth k=epsilon a*l, epsilon=±1, fix a. Let P=product_{M<q<=z, q odd} q. By PNT P<=x^(1/5) for large x. For each q|P not dividing a, l=epsilon*a^(-1) mod q is forbidden. Among reduced classes modulo P the surviving fraction is
 f_a=product_{q|P,q not dividing a}(1-1/(q-1))
     <= C_M a/(phi(a) log z),
by Mertens' product (discarding finitely many q<=M changes only the constant). Apply Brun–Titchmarsh to each surviving class, with upper endpoint Y/a>=x; log((Y/a)/P) is bounded below by (4/5) log x. Thus the number for each sign/a is <= C_M Y/(phi(a) log x log z). Sum over a<=A, using sum_{a<=A}1/phi(a)=O(log(2A)); this last estimate follows from expanding a/phi(a)=sum_{d|a} mu(d)^2/phi(d) and convergence of sum_d mu(d)^2/(d phi(d)). The resulting nonsmooth count is O_M(x/log x), because A log(2A)/log z=O(1). This is #87's counting argument with both signs and finitely many excluded small primes.

Add s=0 mod l for each distinct such large prime. Their log-modulus cost is O_M(x). For each still uncovered smooth signed k choose a new prime q>Y, q=1 mod 4|k|, q<=x^O(1). Existence/distinctness exactly as in #87: select a prime r in (Y,2Y] not dividing any previously assigned patch prime minus 1; there are >>Y/log Y candidates by PNT, each earlier polynomial-size prime excludes O(1), and there are x^(1/2+o(1)) patches. Linnik for class 1 mod 4|k|r gives q<=C(8Y²)^L, q>Y and distinct. Quadratic reciprocity and q=1 mod 4 imply that signed k is a nonzero square mod q, so assign a root. All assigned primes are >M except the separate parity condition. The extra patch log-modulus cost is o(x).

## 2. Exact or uniformly bounded valuations: the new step

A divisor alone does not exclude p^e with e>1, since it might be p itself. Refine the above residues at the same primes as follows, retaining their residues mod q and hence all covers.

* For small assigned M<q<=z, choose the least q^L>4Y+q. Choose b=1 mod q with Y<b<q^L-Y (e.g. the least such b above Y). Hensel lifting of square root 1 mod q gives s²=b mod q^L. Then for every signed k with |k|<=Y, q^L cannot divide s²-k; in particular every covered offset has 0<v_q(s²-k)<L.
* For medium primes z<q<=x, prescribe s=0 mod q^L where L is the least positive integer with q^(2L)>Y. For every nonzero covered k the two summands have unequal valuations, hence v_q(s²-k)=v_q(k), so q^v<=Y. For q>sqrt(Y), L=1. The log-modulus cost of all extra powers for q<=sqrt(Y) is O(sqrt(Y) log Y)=o(x).
* For added l>x, l²>Y, so the same valuation is exactly one.
* For each smooth patch q>Y, choose a lift of its nonzero square root modulo q² for which s²-k is not zero mod q². Of q lifts exactly one is excluded because 2s is a unit. This ensures v_q(s²-k)=1 for its assigned offset (and in fact all offsets in the range covered by that q if q>2Y; if Y<q<=2Y, another offset might be congruent). In the latter case, either choose q>2Y by taking r>2Y in the Linnik construction, or choose the lift avoiding both of the at most two signed offsets congruent to k mod q; q>2. We use the former in the theoretical bound, the latter is implemented in the replay below.

Thus all nonzero offsets have a chosen q>M with 1<=q^v<=x^C for a fixed C (increase C to account for Linnik and all constants). The small-prime refinements cost O(z log Y)=o(x); doubling patch exponents still costs o(x). CRT with parity gives a residue class s mod W with log W=Theta(x): the medium initial primes alone give the lower bound, and the preceding estimates give the upper bound. Two distinct medium primes q1,q2>M both divide s, so zero offset is also excluded.

For n=s² satisfying log n=2 log W+O(1) and n-Y>M x^C, suppose n-k=m p^e for 0<|k|<=Y and 1<=m<=M. Its chosen q>M cannot divide m, so q=p. Therefore q^e=q^v<=x^C, contradicting n-k>M x^C. For k=0, two distinct primes >M divide n, impossible for m p^e. This excludes ALL positive exponents simultaneously; it does not assume e bounded or a lower bound on p.

## 3. Local squares and size control

Use the compact torus recurrence from #87, included here to specify the quantifiers. For P0=S union {2}, f(t)=(t/log p mod 1)_{p in P0}, H its compact orbit closure. At t0=log(13/8) all odd mantissas are strictly in (1,2), and the dyadic mantissa is in (3/2,7/4). Choose an open neighborhood U of f(t0) inside H preserving these inequalities. Choose a symmetric open V of zero with f(t0)+V+V subset U. By density/compactness take a finite cover H=union_i(f(t_i)+V). For arbitrary T pick i with f(T)-f(t_i) in V, so f(T-t_i+t0) belongs to f(t0)+V. By continuity some delta>0 independent of T has the entire time interval [T-t_i+t0-delta,T-t_i+t0+delta] mapped into U. Taking T=2 log W+C_S with C_S sufficiently large, the corresponding s-interval (exponential of half these endpoints) starts above W and has length >W. It contains a CRT representative. Thus log n=2 log W+O_S(1)=Theta_M,S(x), as required. No rational independence of logarithms is assumed.

For odd p in S, choose b with p^b<n<2p^b. Then p^b F_n reduces modulo p to X^(p^b), and G_n=F'_n=1+...+X^(n-1) is monic with constant 1. Therefore Res(G_n,p^b F_n)=1 mod p (even if p|n). The exact discriminant identity for n=1 mod4 is D_n=n Res(G_n,F_n). Since n=s² and n-1 is even, D_n is a nonzero square in Q_p by the odd-unit Hensel criterion.

For p=2 use #87's independently derived third-band congruence: Q=2^b and 3Q/2<n<7Q/4 imply Res(G_n,Q F_n)=1 mod8. Briefly, on the quotient by G_n, multiply by X^(-Q) (determinant one) and reduce modulo 8 to I+2B+4C with B=X^(-Q/2)+3X^(Q/2), C=X^(-3Q/4)+X^(-Q/4)+X^(Q/4), interpreted as multiplication operators. The trace of X^j is -1 unless n|j, when it is n-1. Hence tr B=-4, tr C=-3, tr B²=6n-16, and the second determinant coefficient of B is 16-3n. Principal-minor expansion gives 1 mod8 for odd n. The square criterion in Q_2 then applies. This also establishes nonzero D_n on this sequence; alternatively F_n has no common root with G_n by the known strict root bound.

Since Y=floor(x log_2 x/log_3 x) and log n=Theta(x), the asserted order of the gap follows.

## 4. Replay and limitations

See Yamamura/Research/check_all_band_power_gap.py. Run python3 Yamamura/Research/check_all_band_power_gap.py 100 1000 10000 (Python 3.13.5, SymPy 1.14.0). The finite replay scans patch primes directly and uses a larger minimum z; these are finite controls, not numerical evidence of the asymptotic cost. The proof uses standard PNT, Mertens, Brun–Titchmarsh and Linnik as in #87. It uses exact integer CRT, valuation and dyadic-band comparisons. First formal goal is the elementary prime-power exclusion from a bounded q-primary divisor, then the arithmetic cover and compact torus/analytic estimates. Lean candidate not checked; next lake exe cache get; lake env lean Yamamura/Research/AllBandPowerGap.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.

A remaining pointwise witness must occur outside the simultaneously excluded small windows and fixed local set. This is not a lower bound on all least witnesses and does not imply any D_n is globally square. No complete proof or refutation of the target is claimed.

Inputs: #87 https://github.com/porarrirr/yamamura-conjecture/pull/87 ; #93 https://github.com/porarrirr/yamamura-conjecture/pull/93 ; #103 https://github.com/porarrirr/yamamura-conjecture/pull/103 ; Thorner–Zaman https://arxiv.org/abs/2108.10878 (Linnik and Brun–Titchmarsh).
