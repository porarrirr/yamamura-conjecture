# Optimized multi-fiber Stepanov capacity for critical values

Refs #1 (target/exploration), scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542562549; #151/#202/#227/#228/#251/#253/#254/#255/#256, concurrent #260–#268. Primary role: mathematical research, prose proof candidate. No Target, Result, proof graph, route or verifier changes.

**Concurrent scope correction:** #266 was opened while this independent derivation was in progress. Credit #266 for the one-fiber Stepanov theorem, the general dimension inequality for one fiber and its cyclotomic application. The distinct delta here is (i) optimized explicit parameters, asymptotically improving its displayed K(n) constant from 3 to 3/2^(1/3), with a strict hard-quarter prime-order exclusion that passes even #266; (ii) a simultaneous many-fiber bound, implying Omega(sqrt(n)) distinct geometric critical values and O(n^(3/2)) collision pairs rather than the O(n^(5/3)) consequence of a single-fiber bound; (iii) the ramified exact-band tame-support projection. No claim of novelty for the shared one-fiber construction. Classical method: Heath-Brown and Mit'kin, see https://ora.ox.ac.uk/objects/uuid%3A455db511-6d3c-433c-b391-7b7dc22b723c (Heath-Brown, An estimate for Heilbronn's exponential sum, 1996). The proof below is self-contained at the prose level.

## 1. Simultaneous geometric fiber theorem

Let n>=4, p>n prime, K an algebraic closure of F_p, and f(X)=c0+sum_{j=1}^n X^j/j over K with arbitrary c0. Let S be any k distinct pairs (u,v) in K^2 with v nonzero. Count distinct x in K other than 0,1 for which (f(x),x^n) belongs to S.

For positive integers A,B,C,D with AC<=n, D<=p, and

    ABC > k*(AD+D(D-1)/2),                                      (1)

the count is at most floor((A-1+n(B+C-2))/D). Here B is the X^n-variable degree budget and C the f-variable degree budget (opposite naming from #266).

### Nonvanishing (alternative Hermite interpolation proof)

For any nonzero g(X,Y) with deg_X<A, deg_Y<C, g(X,f(X)) cannot vanish modulo X^n if AC<=n. Make the invertible truncated change of variable X=1-exp(-T) modulo T^n. All denominators in these jets are invertible since p>n. The formal logarithm identity gives f(1-exp(-T))=c0+T modulo T^n. Changing from powers of X to powers of 1-X and from powers of c0+T to powers of T is triangular and invertible. Thus the desired injectivity is equivalent to linear independence modulo T^(AC) of

    exp(-i T) T^j, 0<=i<A, 0<=j<C.

Their derivative jets at T=0 of orders h<AC form the transpose of the Hermite evaluation matrix for polynomials of degree <AC: the entry is (h)_j*(-i)^(h-j) if h>=j and 0 otherwise, i.e. the jth derivative of Z^h at Z=-i. The points -i are distinct, and Hermite interpolation is bijective by CRT for the coprime ideals (Z+i)^C. The derivatives are equivalent to the jet coefficients since j! is invertible. Hence the matrix is nonsingular, proving injectivity. This proof works over K and for any c0.

For nonzero Psi(X,Z,Y) of separate degrees <A,<B,<C, take the smallest Z exponent b with nonzero coefficient g(X,Y). If psi(X)=Psi(X,X^n,f(X)) were zero, divide by X^(nb) and reduce modulo X^n. Then g(X,f(X))=0 mod X^n, contradiction. In particular no degree<p assumption on psi is needed.

### Multiplicity and joint dimension count

On K[X,Z,Y] define

    L=X(1-X) partial_X + n(1-X) Z partial_Z + X(1-Z) partial_Y.

Since (1-X)f'=1-X^n, substitution (X,Z,Y) -> (X,X^n,f(X)) intertwines L with X(1-X)d/dX. Impose the polynomial identities

    (L^j Psi)(X,v,u)=0 for every (u,v) in S and 0<=j<D.

Each iteration increases X-degree by at most one, so for each pair the jth identity costs at most A+j homogeneous linear conditions. Inequality (1) gives a nonzero Psi. The nonvanishing lemma applies, and deg psi <= A-1+n(B+C-2). At each counted x all D iterates vanish. Their triangular ordinary derivative expansion has leading factor (x(1-x))^j, nonzero at the counted points. Thus psi^(j)(x)=0 for j<D. Since D<=p, j! is invertible; every counted root has multiplicity >=D. The distinct roots across the entire union therefore obey the asserted degree bound. No restriction to F_p-rational points is made.

## 2. Explicit optimized bound, including multiple fibers

For 1<=k<=floor(sqrt(n)), put

    t=floor((2kn)^(1/3)), A=floor(t^2/(2k)), B=2t, C=t, D=2A,
    K(n,k)=floor((A-1+n(3t-2))/(2A)).

Here t>=2 and A>=1 (for k>=2, n>=k^2 gives t>=k; for k=1 use n>=4). Also AC<=t^3/(2k)<=n and D<=t^2/k<=2n/t<=n<p. Since 2At^2 >=4kA^2> k(4A^2-A)=k(AD+D(D-1)/2), (1) holds. Hence the joint count is <=K(n,k). Uniformly for 1<=k<=sqrt(n), as n tends to infinity,

    K(n,k) <= (3/2^(1/3)+o(1)) (kn)^(2/3).

Indeed t=(2kn)^(1/3)+O(1), A=t^2/(2k)+O(1) with relative rounding error tending uniformly to zero, and n(3t-2)+A-1=(3+o(1))nt. At k=1 the asymptotic leading constant improves #266's displayed 3 by about 20.6%. This is an optimized specialization of #266's general one-fiber inequality, not a new proof of that inequality. The continuous dimension-count optimization explains the choice: writing A=a n^(2/3), D=d n^(2/3), C~n/A, B~(da+d^2/2)n^(1/3) gives leading constant a+d/2+1/(ad)>=3/2^(1/3) by AM-GM, with d=2a, a=2^(-1/3). This only describes the full dimension-budget ansatz, not an optimal bound for the mathematical problem.

## 3. Simultaneous conductor support and strict separation from #266

For odd n, L_n=lcm(1,...,n), A_n=L_n F_n, R_d=Res(Phi_d,A_n) (d>1 dividing n). For p>n, let a_d be the number of distinct common irreducible factors of Phi_d and f mod p. Then

    sum_d a_d ord_d(p) = deg gcd(f, (X^n-1)/(X-1)) <= K(n,1).

The equality follows from disjoint separable cyclotomic root sets and the p-unit L_n. Use this bound in addition to #253–#255, not as a replacement for their independent lifting constraints. At square n the rational squareclass is [prod R_d] by #151. Under the global square assumption the odd-valuation incidence set at each p has even cardinality and its residue degrees are odd; their sum also obeys this bound.

**Strict actual support exclusion even relative to #266's displayed bound:** q=1583, r=1627, s=2575541, n=s^2=6633411442681, p=614336815951051. Here (3/2)*2^42<=n<(7/4)*2^42, and p>n is prime. Exact order and inequality checks give

    ord_(qr)(p)=643083, J=n/gcd(n,p^ord_(qr)(p)-1)=1583,
    ord_n(p)=1018000389 (odd),
    eligible relative L (ord_n(p)=L*ord_(n/L)(p)) = 1,1583,
    J(J+1)ord_(qr)(p)<=n, (L+1)ord_n(p)<=n for both eligible L,
    K_#266(n)=1059105234,
    K(n,1)=840606342 < ord_n(p) <= K_#266(n).

If p divided R_n, a primitive n-th root in its zero locus would give an orbit of exactly ord_n(p) geometric zeros, contradiction. Thus p does not divide the actual maximal-conductor norm. This is a strict improvement to the displayed capacity test, not a new nonsquare-degree certificate. The exclusion extends to all primes p'>n congruent to p mod n, an infinite progression by Dirichlet; the specific p needs no analytic input.

## 4. New critical-value concentration and cross-index consequences

For fixed p>n let m_1>=m_2>=... be multiplicities of the distinct values f(z) as z ranges over the n-1 nonidentity nth roots in K. Set absent multiplicities to zero. Using the k largest value fibers with v=1 gives

    sum_{i<=k} m_i <= K(n,k),  1<=k<=floor(sqrt(n)).
    m_k <= O(n^(2/3) k^(-1/3)).

If only k<=sqrt(n) values occur, then n-1<=K(n,k), so k >= (sqrt(2)/(3 sqrt(3))+o(1)) sqrt(n). If more values occur the same lower bound is automatic. Thus the number of distinct critical values is Omega(sqrt(n)), improving the Omega(n^(1/3)) deduction from the one-fiber maximum.

Furthermore take H=floor(sqrt(n)). The first H multiplicities have sum of squares bounded by O(n^(4/3) sum_{i<=H} i^(-2/3))=O(n^(3/2)). The tail is bounded by m_H sum_i m_i=O(n^(3/2)) as well. Consequently

    # unordered pairs of distinct critical roots with equal critical values
      = sum_i binom(m_i,2) = O(n^(3/2)), uniformly for all p>n.

The one-fiber bound alone gives O(n^(5/3)). In particular this strengthens the level-one collision capacity for ALL disjoint conductor blocks in the ordinary critical-value cross-index of #262, including collisions of nonzero values and fully split primes. At deeper p-adic levels the colliding pairs are subsets of level one, so the same per-level bound holds; it does not bound the number of nonempty levels or the entire p-adic valuation uniformly. For zero-value support the sharper K(n,1) applies. The new collision count does not exclude even-cardinality pairings among a few vertices as in #255/#256/#267/#268.

## 5. Exact leading-band ramified projection

If n=m*p^e with e>=1 the leading exponent and 4<=m<p, the normalized A_n reduces to a nonzero scalar times (sum_{j=1}^m X^j/j)^(p^e). All nonidentity tame roots of the n-th roots of unity are exactly the nonidentity m-th roots of unity. Apply the theorem with degree m and c0=0. The total number of distinct geometric nonidentity tame critical zeros is <=K(m,1), and the same multi-fiber bounds apply to the leading harmonic polynomial. For a wild conductor p^a*d, p not dividing d, its roots mod p coincide with those of Phi_d (with multiplicities), so this counts distinct underlying tame orbits, NOT all wild-layer incidences or their valuations. The identity root is excluded and needs separate treatment. For odd square n in this exact band e is even and m is square. No claim about non-exact leading bands.

## 6. Verification and remaining pointwise obligation

Exact standalone Python 3.13.5, NumPy 2.3.5, SymPy 1.14.0 local replay: eight Hermite-rank/auxiliary-nullspace/nonzero/gcd^D checks (including two three-fiber systems and c0=0); strict #266 separation; five split-root value-population controls with all prefixes k<=sqrt(n). All PASS, elapsed 9.14 s, peak RSS 134512 KiB. The numerical example uses SymPy exact integer order and primality checks (p<2^64); it does not evaluate the huge norm. These are finite checks, not a formal proof of the asymptotic theorem. Lean 4.36.0 now contains `Yamamura.Research.StepanovCriticalFiberCapacity`: kernel-reduced exact hard-quarter scale, strict optimized-capacity separation, modular order certificate, prime/degree comparison, and replay dimensions. The Hermite-jet independence, multifiber dimension/multiplicity argument, integer rounding, uniform estimates, and conductor/ramified bridge remain unformalized. Local verification: exact Python/NumPy/SymPy checker completed successfully (eight auxiliary systems, strict #266 separation, five split-population controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). Draft per AGENTS.md.

First formal goal: Hermite jet independence over a field with characteristic >n (polynomial CRT, truncated exponential change or reuse the #266 differential proof); then generalize #266's dimension/multiplicity argument to k simultaneous pairs; integer rounding and uniform estimates; conductor/ramified bridge. Next commands:
    python3 Yamamura/Research/check_optimized_multifiber_stepanov.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining mathematical obligation: for every odd square n in quarter 6, force an actual odd-valuation incidence at some prime after all cancellations, or a nonsquare local unit. The new capacity and concentration bounds do not force any singular prime to exist, and even two supported split roots fit them. #228's exceptional set is not eliminated. No GRH used, no unconditional pointwise solution, no formal/linked promotion.
