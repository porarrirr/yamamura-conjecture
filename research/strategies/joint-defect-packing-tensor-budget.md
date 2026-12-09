# Joint lifting-defect packing and mandatory Smith collision mass

Refs #1 (scope comment https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550532077), #253/#254/#373/#395/#396/#397/#402/#412/#413/#414/#415/#417/#421. Primary role: mathematical research; target/exploration. Credit #253 for the coset bound, #373 for tensor lengths, #421 for simultaneous single-prime defects, and #412/#415 for collision budgets. The delta is an aggregate prime-demand packing bound and its weighted tensor budget, not a new per-prime selector or a claim of dominance over fully factored row data.

## Actual norms and definitions

Fix odd n=s^2>1, L=lcm(1,...,n), A=L F_n, D={d>1:d|n}. C_d=Z[X]/(Phi_d,A), R_d=|C_d|=Res(Phi_d,A)>0. These are actual harmonic norms. The groups are finite: A mod 2 is a monomial and Phi_d(0)=1, so the resultant is odd and nonzero. Positivity follows from complex conjugate pairs. Since F_n'=G_n and n and L^(n-1) are squares, with positive discriminant sign, [disc F_n]=[prod_D R_d].

Partition D into disjoint nonempty blocks U,V, and take c>1 dividing every d in V. Let H=lcm of the odd parts of (q-1) for primes q|n. For x coprime to c define delta(x)=c/gcd(c,x^H-1). Fix any set P of primes >n (possibly all). Let K be the actual P-restricted squarefree kernel of prod_{d in U} R_d, i.e. product of the p in P of odd U-block valuation. Put Z_de=|C_d tensor_Z C_e| and T=prod_{d in U,e in V} Z_de; any proved integer multiple of this budget is also valid, as is its restriction to P.

The kernel K can also be obtained from the squarefree kernel of #397's E_U or #402's alternating invariant-factor representative, restricted to P. Exact #396/#391 small-prime valuation parities permit stripping the <=n part. This does not assert that extraction of a squarefree kernel is cheap or that the paper-level local bridge is kernel-checked. The theorem below does not need that bridge: it uses the actual integer norms directly.

Write Delta=delta(K)=prod_{i=1}^h w_i, with w_i distinct prime powers (one per prime dividing Delta). An admissible partition of the index set has at most k nonempty parts, and every part I has load b_I=prod_{i in I}w_i <=s-1. Define tau as the minimum number of parts of any admissible partition, and g_k as the minimum sum_I(b_I-1) for at most k parts. The empty demand has tau=g_k=0; infeasibility means infinity. These are finite combinatorial optimizations on the prime factorization of c, not on a model of the norms.

## Theorem (unconditional, fixed degree)

If all total valuations at the primes in P are even, then:
1. omega(K)>=tau.
2. For every integer k>=omega(K), g_k is finite and T >= K*(n+1)^g_k. More precisely, there exist distinct actual p_I|K, one for each part in an admissible partition with at most omega(K) parts, for which p_I^b_I divides T.
3. In particular T >= K*(n+1)^(sum_i(w_i-1)). Also K >= (n+1)^tau.

Consequently, an infeasible partition for any certified upper bound k on omega(K), or T<K*(n+1)^g_k, proves the existence of a prime p in P with odd total discriminant valuation. With P=all p>n this is an above-degree witness, independent of whether small local witnesses exist. The bound k=floor(log_(n+1) K) is available without factoring K once its exact value is known; equivalently use exact integer power comparisons. A certified collision radical count can also bound k under the even-total hypothesis.

### Proof

Assume all total valuations on P are even. For each p|K, the actual V-block valuation is odd as well, so there are d in U and e in V each with odd p-valuation. Since p>n, cyclotomic reduction at p is unramified, and f_e=ord_e(p) divides v_p(R_e), so f_e is odd. Set B=ord_rad(e)(p), J=e/gcd(e,p^B-1). Then f_e=BJ by odd-prime LTE. In particular B divides H. The actual coset bound of #253/#254 is J(J+1)B<=n: a singular orbit contains full J-root fibres, the grouped harmonic rows vanish at the projected root, and their binomial finite-difference combination has multiplicity J+1 in a nonzero polynomial of degree n/J. Thus J<=s-1. Since c|e and B|H, delta(p) divides J. In particular delta(p)<=s-1 and f_e>=delta(p). This recovers #421's single-prime support restriction.

For every q^a||c, multiplicativity gives
v_q(K^H-1) >= min_{p|K} v_q(p^H-1)
when K>1 (use infinity if a difference vanishes). Equivalently Delta divides lcm_{p|K} delta(p). This also holds for K=1 with empty lcm 1. Assign every entire prime power w_i of Delta to a prime p|K whose defect is divisible by w_i. The assigned nonempty sets partition the demands, and their loads b_I divide delta(p_I). Each load is at most s-1, and the primes assigned to different parts are distinct. This proves the first assertion.

The unramified singular orbit in C_e/pC_e has dimension at least f_e, and C_d/pC_d has dimension at least one. Tensor reduction modulo p therefore gives dimension at least f_e for (C_d tensor C_e)/p(C_d tensor C_e). For a finite abelian group its p-valuation is at least that dimension. Hence v_p(T)>=f_e>=delta(p)>=b_I for an assigned prime p, and v_p(T)>=1 for every p|K, assigned or not. This is the same exact tensor index as #373/#397, not a synchronized substitute. Thus T is a multiple of K times prod_I p_I^(b_I-1). Since p_I>=n+1, T>=K*(n+1)^(sum_I(b_I-1))>=K*(n+1)^g_k.

For integers a,b>=1, ab-1 >= (a-1)+(b-1), so every partition has cost at least sum_i(w_i-1). Also K, a product of at least tau primes >n, is at least (n+1)^tau. This proves all assertions. QED.

## Strict arithmetic comparison and actual controls

For the hard square s=(7*11*13)^3=1003003001, n=1006015020015006001, k_dyadic=59, c=n, H=15, the unit x=1+7*11*13=1002 has delta(x)=7^5*11^5*13^5=1005010010005001. All three coordinate demands are individually <=s-1 (16807,161051,371293), and x^H=1 mod each of 7,11,13. But any pair of the loads exceeds s-1. Thus for an actual complementary kernel K with this defect, three distinct collision primes would be necessary, and T>=K*(n+1)^549148. This demonstrates a strict aggregate arithmetic constraint beyond separate coordinate bounds, not a claim that x or that defect is the actual harmonic kernel at this degree. No evaluation of that enormous kernel has been made.

The independent checker replays two actual full/partial conductor rows using direct F_n coefficients modulo p^2, polynomial gcds and root lifts. At n=441,p=883 all conductors were checked; the sole singular root (order 441) has value 736422 mod p^2. At hard n=14161=119^2,p=44269, all proper conductors were checked; the sole singular root has order 119, lift 1540349933 and value 1802323797=40713p mod p^2. For V={14161}, U the proper conductors, P={44269}, the actual K=p has delta(K)=119=7*17, tau=2 but omega(K)=1. Hence an above-degree witness is certified without evaluating R_14161. This independently reproduces #421's known control, not a new solved degree or an improvement on #421's direct factored prime test.

## Remaining obligation and verification

A universal theorem forcing a violated packing/tensor inequality (or another actual witness) remains open. In particular Delta=1, K=1, fully lifted large primes, and ample tensor budgets are not excluded. This is a stronger necessary aggregate constraint under the square hypothesis, not a proof that any new residual degree is excluded. No GRH, density argument or finite verification is used in the theorem. No changes to Target, Result, active route, proof graph, STATUS, workflows or verifier.

Local independent Python 3 / SymPy 1.14.0 execution PASS: 1960 exact packing vs exhaustive ordered-bin assignments, one hard arithmetic control, two actual harmonic root/gcd/lift controls. Lean 4.36.0 now compiles `Yamamura.Research.JointDefectPacking`: kernel-checked merge-cost arithmetic, numeric demand certificates, exact hard square/dyadic dimensions, and replay dimensions. Product valuations, finite demand assignment, actual Smith tensor support, coset bridge, and concrete harmonic-kernel application remain unformalized. PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md. First remaining formal goal: formalize valuation of products, finite demand assignment and the tensor support bridge. First mathematical goal: bound the actual tensor budget relative to the actual complementary kernel uniformly, including the zero-demand cases.

Replay:
    python3 Yamamura/Research/check_joint_defect_packing.py
    lake exe cache get
    lake env lean Yamamura/Research/JointDefectPacking.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.JointDefectPacking` now compiles under Lean 4.36 and is kernel-checked: merge-cost arithmetic `a+b ≤ (a+1)(b+1)−1` (the bin-merge inequality), hard packing arithmetic at s = 1003003001 (three bins, cost 549148), and dyadic scale dimensions. Registered as graph node `joint-defect-packing-input`. Product valuations, finite demand assignment, actual tensor and coset bridges remain unformalized.
