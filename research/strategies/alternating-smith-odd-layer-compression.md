# Alternating Smith invariant factors: exact odd-layer compression

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550172214), #202/#248/#283/#354/#368/#372/#378/#384/#387/#388/#391/#392/#396/#397/#398. Primary role: mathematical research. Credit #373 for the actual tensor-layer identity and #397 for maximum-cut energy and its mod-four congruence. This note independently corroborates the smaller global representative and fourth-power comparison concurrently obtained in #402–#405; its distinct mathematical contribution is the exterior-power truncation hierarchy below. It does not solve pointwise witness existence.

## Exact theorem (paper proof)

Fix an odd degree n>1, L=lcm(1,...,n), A=L F_n, D={d>1:d|n}, and a nonempty B subset D. Use precisely the actual finite groups C_d=Z[zeta_d]/(A(zeta_d)) of #397, of order R_d, and C_B=direct sum_(d in B) C_d. Nonvanishing is as in #396/#397. Write its integral Smith invariant factors (including any factors 1) in descending divisibility order
    h_1 >= ... >= h_t,  h_(i+1) | h_i.
Put h_(t+1)=1 and
    Q_B = product_(i odd) h_i/h_(i+1).
All quotients are integers. For each prime p let l_i=v_p(h_i), l_(t+1)=0, and b_B(j)=sum_(d in B) b_d(j), with b_d as in #397. Then
    v_p(Q_B) = sum_(i odd)(l_i-l_(i+1))
             = #{j>=1 : b_B(j) is odd} = o_B(p).
Indeed b_B(j)=i precisely on the interval l_(i+1)<j<=l_i. Thus Q_B divides h_1=exp(C_B), since the sum of any subset of the successive nonnegative differences is at most l_1. Also Q_B divides P_B=prod R_d with P_B/Q_B square: P_B/Q_B=(prod_(i even) h_i)^2. In particular Q_B has exactly the squareclass of P_B. For odd square n, disc(F_n)=n L^(-(n-1)) P_D, a positive square times P_D.

Let E_B be #397's maximum-cut energy. For any cut with signs epsilon_d in {1,-1}, x_j=sum_d epsilon_d b_d(j) has parity b_B(j). Each integer square satisfies x_j^2 >= (b_B(j) mod 2) and x_j^2 congruent to b_B(j) mod 2 (as a 0/1 integer) modulo 4. Therefore
    v_p(E_B)=min_cuts sum_j x_j^2 >= o_B(p),
    v_p(E_B) = o_B(p) mod 4.
Consequently Q_B | E_B and E_B/Q_B is a positive integer FOURTH power, without factoring the actual norms, any fixed-prime hypothesis or assuming unramified primes. This strengthens both the size and exact power quotient relative to the maximum-cut compression. In particular Q_B <= exp(C_B)=lcm_(d in B) exp(C_d), and computing Q_B needs no enumeration of cuts.

For every partition B=disjoint union B_i, Q_B divides prod_i Q_(B_i) with square quotient. Indeed at every layer the parity of the sum is the xor of the block parities. This holds at every p. The statement is independent of the chosen ordering of invariant factors equal to 1.

An equivalent exterior-power identity, with r any number of cyclic factors of C_B, is
    Q_B = product_(k=1)^r |exterior^k C_B|^((-2)^(k-1)).
To see this, the exterior power of a sum of cyclic groups decomposes as tensors of k distinct summands (the exterior square of one cyclic group is zero). At p the valuation is sum_j binomial(b_B(j),k). The binomial theorem gives sum_(k>=1) (-2)^(k-1) binomial(b,k)=(1-(-1)^b)/2. This gives the same exact valuation; the rational expression is an integer by the invariant-factor formula. No factorization is required by either construction.


## Distinct delta: truncated exterior-power hierarchy (after concurrent review)

Concurrent #402/#403 independently established the alternating Smith integer and fourth-power comparison, including n=25. #404 gives the further Burgess character-size threshold, and #405 gives the inverse-denominator/CRT refinement. Credit these explicitly; the alternating Smith compression is an independent corroboration, not a priority or new theorem claim relative to them. The distinct delta here is the exterior-power identity above and the following finite truncation hierarchy, together with the separate actual n=21615^2 row.

Write X_k=|exterior^k C_B| and, for r>=1, let U_r=prod_(k=1)^r X_k^((-2)^(k-1)). At odd r, U_r is an integer divisible by Q_B with U_r/Q_B an integer 2^r-th power. At even r, Q_B/U_r is an integer 2^r-th power (U_r is a positive rational and need not be integral). When r reaches the number of nontrivial cyclic factors, U_r=Q_B. Thus odd truncations give exact squareclass representatives without requiring the higher exterior powers, with a stronger perfect-power quotient than squareclass agreement.

Proof: for nonnegative integer b set S_r(b)=sum_(k=0)^r (-2)^k binom(b,k), and D_r(b)=(-1)^r(S_r(b)-(-1)^b). Pascal's identity gives D_r(b+1)=D_r(b)+2 D_(r-1)(b) for r>=1. Also D_r(0)=0 and D_0(b)=1-(-1)^b>=0. Induction on b shows D_r(b)>=0 for every r,b. The truncated parity sum T_r(b)=(1-S_r(b))/2 satisfies
    (-1)^(r+1)(T_r(b)-(b mod 2)) = D_r(b)/2 >=0.
The difference is divisible by 2^r because the omitted terms in the full binomial sum are multiples of 2^r. Sum over all actual Smith layers at each p and use the exterior-power valuations proved above. This proves the stated integral power quotients simultaneously at every prime, including ramified ones. No uniform bound on U_r or Q_B, nonsquareness of either, or pointwise prime coverage follows solely from the hierarchy.

Independent local replay also checked the exterior-power orders by explicit subset gcd products on actual n=9,25 and all of their truncation power quotients, plus 16,641 exact (b,r) binomial comparisons for 0<=b<=128, 1<=r<=129. All PASS. The new elementary Lean candidate proves nonnegativity of an abstract Pascal-error recurrence, not the exterior-power bridge or binomial identification.

## Actual strict comparison and independent checks

For n=25 the exact multiplication matrices over Z[zeta_5] and Z[zeta_25] give P_D with 250 decimal digits, Q_D with 247 digits, and E_D with 253 digits. E_D/Q_D=923521=31^4. The Q_D integer is not square by exact integer square root. This is an already-known hard degree, not an extension of the verified degree frontier. The matrix determinants are independently checked by exact polynomial resultants.

A larger actual strict row: s=21615, n=467208225 in the third dyadic quarter, p=199, e=3, m=59, p not dividing n. The gcd of H_59 and X^n-1 over F_199 is exactly the product of the four linear factors with roots 102,115,155,106 of orders 99,99,99,3. Their Teichmueller lifts modulo p^2 give values of p^e F_n modulo p^2 equal to 19303,11343,9950,12338 respectively, all nonzero multiples of p. All other nonidentity roots are nonsingular; hence the only nonzero Smith profiles are b_99=(3), b_3=(1). This gives v_p(E_D)=4, v_p(Q_D)=0. It is NOT an odd-valuation witness at 199: the valuation parity is even, and no claim about the normalized unit is made. This is an actual strict fourth-power removal, not an abstract profile or new solved degree.

Python 3.13.5/SymPy 1.14.0 locally executed checker: full exact resultant/SNF at n=9,25; direct modular polynomial gcd and sparse exact p^2 evaluation for the larger control. PASS. An exploratory n=49 full SNF timed out and is omitted from the committed replay. Lean 4.36.0 now compiles `Yamamura.Research.ExteriorSmithTruncation`: kernel-checked abstract Pascal-error nonnegativity plus exact hard compression dimensions and replay dimensions. Exterior-power order identities, signed Pascal remainder, Smith invariant-factor quotient, cyclotomic norm bridge, and concrete valuation-one applications remain unformalized. Local verification: PASS exact Python/SymPy checker (full exact resultant/SNF at `n=9,25`, hard `n=467208225,p=199` four-root control, 16,641 binomial comparisons); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md.

## Remaining proof obligation

This is a smaller exact representative of the **actual** global squareclass. Combining it with #396, for any odd p the exact local test can be applied to Q_D instead of P_D or E_D, because their ratios are squares. An odd o_D(p) gives a witness, and an even o_D(p) may still give a nonsquare normalized unit. Primes above n are included, without band eligibility.

The uniform inequality Q_D <= exp(C_D) and the fourth-power removal do not imply nonsquareness. In particular neither Q_D=1 nor Q_D a positive square >1 is excluded uniformly. No new degree range or general prime existence is proved. To use this for a pointwise theorem one still needs an arithmetic constraint on the actual invariant factors (e.g. a uniform square-gap bound for Q_D or an actual odd-layer/negative-unit witness). Neither density nor the abstract possibility of an odd layer supplies that constraint.

First formal goal: compile the Pascal-error module, then formalize the truncated binomial identity and actual exterior-power bridge. Reproduction:
    python3 Yamamura/Research/check_exterior_smith_truncation.py
    lake exe cache get
    lake env lean Yamamura/Research/ExteriorSmithTruncation.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target, Result, graph, route, STATUS, workflow or verifier changes.

## Lean verification status

`Yamamura.Research.ExteriorSmithTruncation` now compiles under Lean 4.36 and is kernel-checked: nonnegative signed Pascal remainder — any `F(r+1,b+1)=F(r+1,b)+2F(r,b)` with nonnegative edges is everywhere nonnegative (`pascal_error_nonneg`, the truncation power-quotient input). Registered as graph node `exterior-smith-truncation-input`. Truncated binomial identification, exterior layer counts, and the actual exterior bridge remain unformalized.
