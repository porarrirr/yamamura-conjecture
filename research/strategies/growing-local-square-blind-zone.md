# Growing local-square blind zones at actual prime-square degrees

Refs #1 (target/exploration), scope comment 7545491825; #69, #87, #142, #151, #158, #163, #227, #233, #250, #283/#284, #288, #301, #305/#307/#308, #310–#313, #315, #318–#320, #322/#323, #325–#328. Primary role: refutation research of a bounded-witness auxiliary route, not a refutation of Yamamura. No proof-graph status promotion.

## Exact theorem (unconditional prose proof candidate)

Write log_j for the j-fold natural logarithm. For every fixed 0<c<1, fixed modulus M>=1 and reduced residue class b modulo M, there exist arbitrarily large primes q congruent to b modulo M such that n=q^2 is strictly in dyadic quarter 6 and, simultaneously for EVERY prime p <= c log_2(n) log_3(n)/log_4(n), both actual integer norms

R_d(n)=Res(Phi_d,L_n F_n), d=q,q^2, L_n=lcm(1,...,n),

are squares in Q_p. Both norms are also local squares at p=q. Hence the actual discriminant is a local square at all these primes. This asserts no global square and gives no counterexample to the target.

More generally, for any fixed positive integers u,a with 3 not dividing u and u odd, the conclusion on *every* factor R_d(n), d>1 dividing n, holds for an unbounded sequence n=u^2 q^(2a) in the same quarter, with the same growing cutoff; the additional p=q claim is asserted only when u=1.

### 1. Factorwise Band-1 identity

Let p be odd and p^e <= n < 2p^e, e>=1. Then A=L_n/p^e is an integer p-adic unit. Modulo p the entire integral polynomial L_n F_n is A X^(p^e): every other denominator has smaller p-valuation. For every odd d>1 dividing n, Phi_d is monic with even degree phi(d) and constant 1. Resultant specialization (valid even at ramified conductors) gives
R_d = A^phi(d) mod p.
It is a nonzero square modulo p, and hence a square in Q_p by Hensel. This holds for every actual factor individually, not merely for the product. If n=q^(2a) then p=q is automatically in Band 1.

### 2. Dyadic actual factors

For n odd in the strict third quarter, k=floor(log_2 n) in the binary (base-two) sense, t=2^(k-2), so 6t<n<7t. Put A=L_n/(4t), odd. In Z/8Z the polynomial A^{-1} L_n F_n is
X^(4t)+2X^(2t)+6X^(6t)+4(X^t+X^(3t)+X^(5t)).
For d>1 odd, let x=zeta_d^t, which permutes the primitive dth roots as zeta varies. Divide by the monomial x^4. The resulting Laurent expression is
B(x)=1+2(x^(-2)-x^2)+4(x^(-3)+x^(-1)+x).
Multiplication in the cyclotomic integer ring modulo 8 gives
B(x)B(x^-1)=1+4(x^4+x^-4+x^3+x^-3).
Pair all primitive dth roots by inversion. Their monomial factors cancel and A^phi(d)=1 mod 8. Multiplying the pair formulas, cross terms vanish mod 8, so
R_d=1+4(c_d(4)+c_d(3)) mod 8,
where c_d(j) is the Ramanujan sum. If gcd(d,6)=1, both c_d(4) and c_d(3) equal mu(d) (Mobius inversion on roots of unity). Thus R_d=1 mod 8, a square in Q_2. The congruence of rational integers follows from the congruence in the ring of integers because 8 O_K intersect Z=8Z. Credit #69 and the composite dyadic-factor PRs for the existing factorwise mod-8 formula; this is an independent short derivation, not a novelty claim.

### 3. Quantitative recurrence, with prime roots rather than a fixed-base tower

Fix a real y sufficiently large, let A0=ceil(y), and set delta=1/100. For each odd prime p<=y partition the unit circle [0,1) into m_p=ceil(log(p)/delta) equal half-open intervals. Define B_y=product m_p over these primes. Of the B_y+1 vectors
(j A0 log(2)/log(p) mod 1)_p, 0<=j<=B_y,
two occupy the same product cell. Subtract. There exist an integer k with A0<=k<=A0 B_y (a positive multiple of A0), and integers e_p with
|k log(2)-e_p log(p)|<=delta.
For large y all e_p>=1, since k>=y and log(p)<=log(y).

Consider the full real interval
(8/5) 2^k < n < (33/20) 2^k.
It lies strictly within quarter 6. For every n in it, each odd p<=y satisfies
(8/5) exp(-delta) < n/p^e_p < (33/20) exp(delta),
which is strictly inside (1,2). This is a simultaneous *actual* Band-1 condition.

For the prime-square assertion take n=q^2. The interval for q is
sqrt(8/5) 2^(k/2) < q < sqrt(33/20) 2^(k/2).
The classical prime number theorem in fixed arithmetic progressions guarantees a prime q in the chosen reduced class for every sufficiently large k; the interval has fixed positive relative length. In particular q>y for large y. For the more general assertion n=u^2 q^(2a) divide the two endpoints to the power 1/(2a) by u^(1/a); the relative interval is again fixed and positive. No GRH, prime-gap conjecture or linear independence of logarithms is used. The thresholds may depend on u,a,M,b. Every prime in the interval satisfies the required local conclusions, not just one selected prime.

### 4. Inverting the bound

By the ordinary prime number theorem,
log B_y = sum_{3<=p<=y} log ceil(100 log p)
 <= pi(y) log(100 log y+1)
 <= (1+o(1)) y log log y / log y.
Also log n <= k log 2 + O(1), so
t_n := log log n <= log A0 + log B_y + O(1)
 <= (1+o(1)) y log log y/log y.
Meanwhile n grows without bound because k>=ceil(y). The function f(t)=t log t/log log t is increasing for sufficiently large t. Applying f to the upper bound yields f(t_n)<=(1+o(1))y. Hence for each c<1, eventually c f(t_n)<=y. This proves the claimed growing cutoff c log_2(n) log_3(n)/log_4(n), with iterated natural logs (unrelated to the binary logarithm in the quarter definition).

For n odd square, the exact discriminant formula from F'_n=(X^n-1)/(X-1) gives [disc(F_n)]=[product_{d|n,d>1} R_d] in Q*/Q*^2: sign is positive, n is a square, and the L_n^(n-1) normalization is a square. Thus all the factorwise local squares imply the stated discriminant conclusion.

## Distinct delta and limitations

#163 obtains the same asymptotic scale for fixed two-prime-base exponent families, while #158 treats fixed prime-base towers and fixed pools. The new scope here is the genuine prime-square subproblem (variable prime q, exponent exactly 2), arbitrary fixed reduced prime-root progressions, all factors individually square at a growing pool of actual local fields, and the fixed-cofactor/fixed-exponent extension. It bypasses rather than assumes the abstract cancellation models of #325. This rules out a universal witness cutoff of the stated size, including a test of the ramified root prime in the prime-square case. It does NOT rule out witnesses above this cutoff, or certificates using real heights, larger primes, or full actual norm factorization. No upper bound on common odd support or exclusion of D=1 is obtained, and #310/#312's spectral obstruction is not removed. #328's high/shallow support remains open. No new globally solved degree is claimed.

## Verification and handoff

Python 3.13.5/SymPy 1.14.0 exact standalone controls: q=7,59,157 have actual first-band conditions at all odd primes <=5,7,11 respectively and at q; 10 direct modular integer resultant comparisons; three exact dyadic coefficient controls. Two recurrence controls at y=3,5; bounded search at y=7 (5000 multiples) found none, which is not a counterexample to the pigeonhole bound. The script is transcribed from the executed local checks. Lean 4.36.0 now contains `Yamamura.Research.GrowingLocalSquareBlindZone`: kernel-reduced exact hard-quarter positions, simultaneous first-band rows for the three controlled prime squares, dyadic coefficient-position shape, and direct-control count. The finite box pigeonhole recurrence, Band-1 resultant specialization, dyadic pair product formula, AP prime distribution theorem, and asymptotic inversion remain unformalized. Local verification: PASS exact Python/SymPy replay (three first-band controls, 10 direct actual modular resultant checks, exact recurrence controls at y=3,5); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No Target/Result/graph/STATUS/workflow/verifier changes.

First formal goal: finite box pigeonhole with a positive difference k, then formalize resultant specialization on Band 1 and reuse the verified dyadic theorem and factorwise pair formula; finally fixed AP prime number theorem and asymptotic inversion. Next mathematical goal: prove a pointwise witness above the growing cutoff (including q-independent or q-dependent high-band selection), or prove actual large/shallow norm support cannot cancel including D=1. Replay:
python3 Yamamura/Research/check_growing_local_square_blind_zone.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py

## Lean pigeonhole input

`Yamamura.Research.BoxPigeonholeInput` kernel-checks the first formal goal inputs: finite-box pigeonhole (a map from a larger index set into a smaller box has two distinct colliding indices) and positive index-difference extraction (`i ≤ j`, `i ≠ j` implies `0 < j − i`). Registered as graph node `box-pigeonhole-input`. The simultaneous box recurrence assembly, factorwise resultant specialization, dyadic factor identity, PNT in arithmetic progressions, and asymptotic inversion remain unformalized.
