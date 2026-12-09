# Third-band ratio order: primitive negative candidates and inert singular exclusion

Refs #1, #93, #104, #151, #174, #203 (target, exploration). Scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541804207. Primary role: mathematical research. All new statements are proof candidates, not kernel-checked. No Target/Result/graph/route changes.

## 1. A third-band witness criterion

Let n=s²>1 be an odd square, p>13 prime, e>=1, Q=p^e, 3Q<=n<4Q. Over an algebraic closure of F_p let alpha,beta be the distinct nonzero roots of 2X²+3X+6; neither is 1, alpha+beta=-3/2, alpha beta=3. Write w=alpha/beta, with d=ord(w).

By the third-band bridge (#93/#174/#203), the square class of the p-integral normalized discriminant when nonzero is represented by
    (2/11)(alpha^n-1)(beta^n-1).
Indeed Q F_n reduces to H_3^Q, H_3=X(2X²+3X+6)/6; the leading coefficient contributes an even exponent, G_n(0)=1, and (alpha-1)(beta-1)=11/2. This holds also when p|n, since resultants count multiplicities and both n and Q^(n-1) are rational squares.

If d|n, then alpha^n=beta^n=c in F_p: in the split case this is immediate; in the inert case the powers are exchanged by Frobenius and equal. If additionally 3^n!=1 mod p, then c²=3^n!=1 so c!=1. Thus the normalized class is [22], and (22/p)=-1 proves nonsquareness. In fact the weaker condition c!=1 is sufficient.

This ratio-order criterion is distinct from imposing ord_p(3)|n (the norm condition). The latter is not needed, and the simple sufficient condition here is its negation.

## 2. Exact Lucas sequence and primitive candidate theorem

Define W_0=1, W_1=-1, W_(j+2)=-5W_(j+1)-16W_j. For r=2j+1 odd and p>13,
    p|W_j iff w^r=1.

Proof: over C take A,B roots of X²+3X+12, so A-B has square -39 and AB=12. Put V_m=(A^m-B^m)/(A-B), the integral Lucas recurrence V_0=0,V_1=1,V_(m+2)=-3V_(m+1)-12V_m. Since A²+B²=-15 and A²B²=144, the odd-index subsequence divided by 3^j obeys the W recurrence with the stated initial values; hence V_(2j+1)=3^j W_j. Mod p, A,B are 2alpha,2beta. Since p>13, both A-B and A,B are nonzero. This proves the equivalence.

For every odd r>1 coprime to 5,
    Jacobi(22, |W_((r-1)/2)|) = -1 if r=1 or 7 mod 10, +1 if r=3 or 9 mod 10.
All denominators in this assertion are positive odd integers coprime to 22. Proof: for j>=1, W_j=5 mod8 for even j and 7 mod8 for odd j, by the recurrence. The W sequence mod11 has period 5 with values 1,10,0,5,8 (repeat the initial pair); hence 11|W_j iff j=2 mod5 iff 5|r. W_j is odd and nonzero. Quadratic reciprocity gives (11/|W_j|)=(-1)^((W_j-1)/2)(W_j/11) also for negative W_j, since (-1/11)=-1 compensates for changing sign. Multiplying by (2/|W_j|) gives -(W_j/11) for either parity of j>=1. The period yields exactly the displayed table.

Also W_j is never divisible by 3 (its mod3 values alternate 1,-1) or by 5 (W_(j+2)=-W_j mod5). At p=7 or 13 the symbol (22/p)=+1. Therefore every negative Jacobi sign above guarantees some p>13 dividing W_j to odd valuation and with (22/p)=-1.

Stronger, let q be any odd prime other than 5 and define b=1 for q=1,7 mod10, b=2 for q=9 mod10, b=3 for q=3 mod10. Put r=q^b, m=r/q. Then there is p>13 with (22/p)=-1 and **exact** ratio order r.

Indeed W_((m-1)/2) divides W_((r-1)/2). The unnormalized V_r/V_m is the integer symmetric sum of powers of A^m and B^m (a geometric sum with q terms), so V_m divides V_r. W_((m-1)/2) is coprime to 3 and dividing the odd-index normalization proves the W divisibility. The absolute quotient has negative Jacobi(22,.) by the sign table (W_0=1), since the numerator sign is negative and the denominator sign positive. Choose a negative-character p>13 from the quotient. If p|W_((m-1)/2), then A^m=B^m modulo p, and V_r/V_m as a polynomial symmetric sum reduces to q B^(m(q-1)), nonzero unless p=q. But p=q>13 cannot have nontrivial ratio order dividing the q-power m, since w belongs to F_(p²)^* of order p²-1 and w!=1. (For m=1 the denominator is 1.) Thus p does not divide the previous W factor. Its order divides r but not m, proving exactness. No factorization-efficiency claim.

For n=s², this gives at least one negative-character candidate for every odd s>1 except possibly s=5^a and s=5^a q with q=3 mod10 prime and exponent one: if s contains a prime 1,7,9 mod10, use the corresponding q^b|s². If a prime 3 mod10 has exponent at least two, its cube divides s². If there are two distinct primes q,t both 3 mod10, r=q²t=7 mod10 divides s², so the raw negative Jacobi sign suffices (exact order r not asserted for this mixed case).

Admissibility and nonsingularity are separate. The candidate prime need not satisfy 3p^e<=n<4p^e for any e; nor does its sign by itself exclude 3^n=1. In the inert case, if n is a pure power of q and r=q^b, exact ratio order implies q|p+1, hence q does not divide p-1. Then ord_p(3)>1 cannot divide n and nonsingularity is automatic. In the split case or a composite n the extra norm condition can be checked separately.

## 3. Inert singularity: simultaneous order divisibility and exact offset certificate

Suppose p>13, (-39/p)=-1, n odd, n=3p^e+k in the third band, and the normalized resultant vanishes. Then alpha^n=1 or beta^n=1, hence both equal 1 by Frobenius. Define d_+=ord_p(3), d_-=ord_(p²)(w). Both are odd, both divide n, both exceed 1, and gcd(d_+,d_-)=1, since d_+|p-1 and d_-|p+1 (w^p=w^-1). In particular for odd e,
    d_+|k+3, d_-|k-3.
For even e both divide k+3. This improves the single norm condition #93 by preserving the independent norm-one order. For odd e an inert singularity requires two distinct prime divisors of n at most k+3 (provided k>=6), one at most k-3. Thus a rough square root with at most one distinct prime factor <=k+3 cannot be singular here. This includes arbitrary composite roots, not just prime powers.

For odd e and even k>=6 the exact integer restriction is
    p | gcd(3^(k+3)-1, |W_((k-4)/2)|).
It uses the Lucas equivalence above with odd r=k-3. It is necessary, not sufficient. Equivalently one can use T_0=2,T_1=-5,T_(m+2)=-5T_(m+1)-16T_m, with T_r-2*4^r=-13 W_((r-1)/2)^2 for odd r (expand (A^r-B^r)^2/(AB)^r after scaling by 4^r). This independent identity is checked in the replay.

For e=1, n an odd square and p>13 in band three, k>=6 (k=0 impossible, k=2 excluded mod3, k=4 gives 3p=(s-2)(s+2), impossible for odd s>=9). Also p>k and k!=2 mod3. We check every even 6<=k<=20000 with k!=2 mod3, 6665 offsets. Exact integer gcd and complete trial division of these small gcds leave only (k,p)=(3748,3851),(6474,34511) with p>max(k,13); neither 3p+k is square. The maximum gcd is 34511. Thus for **every odd square degree, without a bound on its size**, all inert primes in this finite-offset e=1 region give a nonzero normalized resultant. This is not a negative-character guarantee. No extension of this finite-offset exclusion to arbitrary k or e is claimed.

## 4. Actual witnesses, tower subsequences, and precise failure of admissibility

The replay independently exponentiates alpha in the full quadratic algebra, not the Lucas recurrence, for eight explicit hard-third-dyadic-quarter square witnesses. Examples (r,p,s,e,ord_p(3)):

    (7,71,10059,4,35)
    (11,241,451,2,120)
    (17,17341,30039,2,4335)
    (27,107,20079,4,53)
    (31,54311,465,1,27155)
    (37,73,10101,4,12)

For p=241 and r=11, p=73 and r=37, p=2293 and r=37, ord_p(3) is even so every odd n divisible by r satisfies the extra norm condition. Whenever the p-power band is admissible, these are actual witnesses. Each has infinitely many odd square degrees in the hard dyadic quarter: pick a phase of 3.5*p^e with positive margin inside the dyadic interval [3*2^a/2,7*2^a/4) using irrationality of log_2(p); rounding its square root to an odd multiple of r gives an error O(p^(e/2)), eventually smaller than the margins of both bands.

There are also infinitely many hard-quarter witnesses along each of the pure prime-root towers n=q^(2a) for q=3,7,11,17,31,37. For fixed corresponding p=107,71,241,17341,54311,73, the respective ord_p(3) is 53,35,120,4335,27155,12, none a pure q-power; the norm condition always holds. For q=3 require a>=2 for 27|n. Exact seeds (q,p,a,e) are (3,107,75,35), (7,71,123,112), (11,241,54,47), (17,17341,107,62), (31,54311,24,15), (37,73,59,99). Both band inequalities are strict at these seeds. On the compact two-torus of the phases of 2a log(q)/log(p) and 2a log(q)/log(2), positive returns arbitrarily close to zero occur infinitely often by compactness (or pigeonhole); adding them to a seed gives infinitely many exponents in the same open phase box. No independence assumption on these logs is needed. Not a claim about every exponent.

Pointwise limitation: n=81 has Jacobi(22,|W_40|)=-1, but the only admissible p>13 in band three at any e is 23, and alpha^81 is not scalar in its quadratic algebra; hence no ratio-order witness of this type exists at n=81. This is a counterexample to promoting the universal candidate statement directly to pointwise admissibility, not a counterexample to Yamamura.

## 5. Replay and handoff

    python3 Yamamura/Research/check_third_band_ratio_order.py

Python 3.13.5 / SymPy 1.14.0 local exact replay PASS (3.53 s, 144012 KiB peak RSS): 1001 direct Lucas/trace integer identity controls, all applicable Jacobi signs through r=2001; 6665 offset gcds and complete trial division; 13 prime-power quotient sign controls; eight independent quadratic-algebra hard-quarter witnesses; six tower seeds; explicit n=81 obstruction. The source was transcribed to the research branch; fresh-checkout replay not run. This does not prove the general identities by computation; proofs above give the unbounded statements.

Lean/lake/elan absent from PATH, git ls-remote failed DNS (Could not resolve host: github.com). Lean/cache/repository unit tests/verifier NOT RUN. The module ThirdBandRatioOrder.lean is a standalone unverified algebraic proof candidate. First unresolved formal goal: kernel-check equal powers and paired product, then formalize the Lucas odd-index normalization and the five-term mod11 cycle, connect to #174/#203. First unresolved mathematical goal: obtain a prime in the required band (or cover the degrees where no ratio-order prime is admissible), and handle all other square degrees. Neither the new candidate pools nor the finite nonvanishing certificate solve that pointwise issue.

Next:
    python3 Yamamura/Research/check_third_band_ratio_order.py
    lake exe cache get
    lake env lean Yamamura/Research/ThirdBandRatioOrder.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No complete proof or refutation, no formal/linked graph promotion.
