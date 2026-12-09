# Nested near-half offset characters: uniform Fourier control with overlapping supports

Role: mathematical research; target/exploration, refs #1, #68, #151, #185, #89. Scope comment 7541828459. This proves a general residue-character distribution statement, not the pointwise existence of prime candidates.

## Statement

Let 4 <= a_1 < ... < a_J be arbitrary integers (J>=1), r_i=5^a_i, k_i=r_i-2, C_i=(2^r_i+1)/3, R=rad(C_J). For every prime q|R put S_q={x in F_q : ( (x^2+2)/q )=-1}. Let S be the odd residue classes modulo 2R whose reduction lies in S_q at every q. Define
    chi_i(s)=epsilon_i Jacobi(s^2+2-r_i,C_i), epsilon_i=(-1)^(a_i+1).
Then S is nonempty, every chi_i is a sign on S, and for each sigma in {+1,-1}^J, under the uniform distribution on S,
    |2^J Pr(chi=sigma)-1| <= B(r_1)
    B(r)=3 / ((sqrt(2r)-1)(1-2/sqrt(5))) < 15/17.
In particular all 2^J patterns occur, with conditional fraction at least (2/17)2^(-J). The error tends to zero as a_1 grows, uniformly in J. Every pattern occurs in arbitrarily large hard-third-quarter root intervals because it has a nonempty periodic residue class. The full supports of these characters are nested, not coprime.

## Proof

For a>=1 write X=2^(5^(a-1)), L_a=X^4-X^3+X^2-X+1. Then (2^(5^a)+1)/3=prod_{b=1}^a L_b. L_a is odd and congruent to 2 mod 3 (X=-1 mod3); hence L_a is not a square and has a prime factor with odd valuation. No factor is 5: X=2 mod5 and L_a=(X+1)^4 mod5. For q|L_a, X^5=-1 modq; X cannot equal -1 as L_a(-1)=5. Thus ord_q(X)=10, and ord_q(2)=2*5^a. In particular q>=2*5^a+1, q=1 mod5 and (5/q)=+1 by quadratic reciprocity. Distinct layers have disjoint full supports. This elementary argument also recovers the relevant special case of #89.

All powers 5^a are nonzero squares mod q for every q|R, even for a beyond the largest selected exponent. Thus x^2+2 nonsquare excludes x^2+2=5^a for EVERY a. This avoids all singular residues at the entire overlapping support simultaneously, independently of J. The elementary quadratic character identity sum_x ( (x^2-c)/q )=-1 for c!=0 (count (x-y)(x+y)=c) gives |S_q|=(q-(-2/q))/2 >=(q-1)/2. CRT gives the asserted nonempty product space.

For odd s, if p_i=(s^2-k_i)/2 is prime and s^2>3k_i and p_i>3, it lies in (s^2/3,s^2/2). Since s^2=1 mod8, C_i=3 mod8 and p_i=(3-r_i)/2 mod4, quadratic reciprocity gives
    (3(2^(s^2)+1)/p_i) = (C_i/p_i)
      = -(-1)^((p_i-1)/2) Jacobi(s^2-k_i,C_i)
      = chi_i(s).
Here Fermat gives 2^(s^2)=2^r_i modp_i, and (2/C_i)=-1. On S no p_i divides C_i. Thus any negative sign at a prime candidate is a genuine non-square discriminant certificate by #151/#68. Positive signs alone do not imply global squareness.

For a nonempty subset I of indices let j=max I. Choose a prime q with odd valuation in L_(a_j). It occurs to odd valuation in C_j and in none of C_i for i<j. The q-local factor of prod_{i in I} chi_i is therefore the single character of g(x)=x^2+2-r_j. All other local factors have absolute expectation <=1. Write f=x^2+2. The polynomials f and g are squarefree, with disjoint roots over the algebraic closure: q>2r_j, so neither constant vanishes and r_j is nonzero. The classical multiplicative Weil bound for the squarefree quartic fg is |sum_x chi_q(fg)|<=3 sqrt(q) (e.g. Iwaniec–Kowalski, Analytic Number Theory, Thm 11.23). The two-term difference-of-squares sum for g equals -1. Since 1_{f nonsquare}=(1-chi_q(f)-1_{f=0})/2, we obtain
    |sum_{x in S_q} chi_q(g(x))| <= (1+3sqrt(q)+2)/2.
Divide by |S_q| >= (q-1)/2 to get 3/(sqrt(q)-1). CRT factors the moment, so
    |E prod_{i in I} chi_i| <= 3/(sqrt(2 r_j+1)-1).
Expanding prod_i(1+sigma_i chi_i) gives the exact binary Fourier inversion for 2^J Pr(chi=sigma). Group the nonempty subsets by maximum j (2^(j-1) subsets). Because r_j>=5^(j-1)r_1, the sum of their error bounds is at most
    sum_{j>=1} 2^(j-1) * 3/(sqrt(2r_1)*5^((j-1)/2)-1)
    <= 3/((sqrt(2r_1)-1)(1-2/sqrt(5))).
For r_1>=625, sqrt(2r_1)>35 and 2/sqrt(5)<9/10 imply B<30/34=15/17. No asymptotic interchange is required: the finite sum is bounded by a positive convergent geometric series. A periodic class of odd roots occurs in every sufficiently long interval; the hard-quarter root intervals [sqrt(3/2)2^t,sqrt(7/4)2^t) have unbounded length.

## Consequences and exact remaining gap

Unlike #185's disjoint-support theorem, the present estimate controls arbitrary overlapping nested offsets with no loss proportional to the number of common layers or the number of offsets. The safe restriction costs density prod_q |S_q|/q among odd roots, which may be very small; the displayed probabilities are CONDITIONAL on this restriction and not a uniform density theorem for all roots. The all-positive and all-negative words are both possible for arbitrary J. This eliminates the idea that nested-support algebra alone can force a negative sign at every root. It also isolates a stronger target for a different approach: pointwise joint control of prime candidates and signs outside the periodic restriction. In particular p_i need not be prime; some exponent choices even have a fixed divisor at 3 (mixed parities). No assertion about simultaneous primes, about all large roots, or about the full conjecture follows. The direct pointwise existence problem remains open. 

## Replay and handoff

Python 3 / SymPy 1.14.0: exact standalone replay of check_nested_offset_fourier.py passed. Two exact layer factorizations (11 and 251*4051), 215,505 checks, 624 independent prime comparisons, exact joint counts for a=1,2 using both convolution and Fourier inversion. These small cases test the identities, not the infinite theorem or its threshold; the latter uses the analytic Weil bound and the proof above. The sign counts for (a_1,a_2)=(1,2) on 1,265,625 safe classes are (--)=379669, (-+)=379706, (++)=253162, (+-)=253088. All arithmetic comparisons use integers or Fractions. Lean/lake unavailable; Lean 4.36, cache, project tests, verifier NOT RUN. First formal goal: the nonprimitive exclusion and order of 2 modulo every layer prime, then CRT product expectations and elementary quadratic sum; the Weil quartic bound is an explicit existing theorem dependency, not an axiom or an established Lean declaration. Next commands:
    python3 Yamamura/Research/check_nested_offset_fourier.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
No change to Target, Result, route or proof graph; candidate status only.
