# Actual invariant-factor compression and wild-layer alignment

Refs #1 (target, exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550164744), #202/#248/#283/#354/#368/#372/#378/#384/#386/#387/#388/#391/#392/#396/#397. Primary role: mathematical research. Credit #373 for tensor length, #386 for wild Smith prefixes, #396 for the exact critical-value valuations, #397 for the conductor-cut energy. No final proof or new degree coverage.

## 1. Global invariant-factor theorem

Fix odd n=s²>1 and A=L F_n, L=lcm(1,...,n), D={d>1:d|n}. For any nonempty B subset D use the actual finite abelian groups C_d=Z[X]/(Phi_d,A), and C_B=direct sum of C_d. They are finite by nonvanishing of the critical values (see #396). Write the global invariant factors of C_B as a_1|...|a_t, allowing factors 1 and putting a_0=1. Define

    J_B = product_{1<=i<=t, t-i even} (a_i/a_(i-1)).
    
This is an integer, equal to the alternating quotient a_t/a_(t-1)*a_(t-2)/... (with a_1 included if t is odd). The trivial group has J_B=1. The theorem is

    J_B | exp(C_B),
    [J_B] = [prod_{d in B} R_d],
    J_B | E_B,   E_B/J_B is an integer fourth power,

where E_B is the actual #397 max-cut compression. Thus the entire squareclass has a representative bounded by the exponent of the actual critical-value group, not its order or the possibly much larger cut energy. For any integer u in every ideal (Phi_d,A), d in B, J_B divides u. The new representative is computable by determinantal divisors of actual multiplication matrices with integer operations (not a promised efficient algorithm).

Proof: at p, put alpha_i=v_p(a_i) in increasing order and b(j)=# {i:alpha_i>=j}=sum_d b_d(j), where b_d(j) are the actual Smith layer dimensions. The suffix of the ordered list above a given j has b(j) members. The alternating signs from the last member give sum 1 if b(j) is odd, 0 otherwise. Consequently

    v_p(J_B)=o_B(p):=sum_{j>=1} (b(j) mod 2).

This is between 0 and alpha_t, and equals v_p(prod R_d) modulo 2. For every conductor cut S the signed layer sum z_j has parity b(j), so z_j² >= b(j) mod 2 and z_j²-(b(j) mod 2) is a nonnegative multiple of 4. Summing then minimizing over cuts proves the fourth-power quotient via #397. No simultaneous optimal conductor cut is assumed. The exponent assertion follows also from exp(C_B)=lcm_d exp(C_d), and exp(C_d) Z is the contraction of (Phi_d,A) to Z: an integer annihilates the quotient iff it kills its identity element. Positivity and unique factorization prove all rational squareclass and integer fourth-power assertions. The result is sharp for compression by layer sums: splitting the actual group into invariant factors and alternating signs achieves each individual layer minimum simultaneously at all primes.

## 2. Connect the exact local theory to this global representative

At any prime p, put a=v_p(n), r=n/p^a, e=floor(log_p n). The following odd-p formula uses the exact valuations proved at paper level in #396, not an independent proof of those valuations. In the local cyclotomic product at d|r, for each tame Frobenius orbit O of degree f and wild layer h>=1, let E=phi(p^h). Over the corresponding local DVR, p is a unit times pi^E; if the actual critical value has uniformizer exponent k, its quotient has layer dimension over F_p

    b_(O,h)(l)=f*min(E,max(0,k-(l-1)*E)).

Proof: in the quotient by pi^k the l-th p-layer is the quotient of ideals pi^min((l-1)E,k) and pi^min(lE,k); each successive pi-quotient has dimension f. Scalar L/p^e is a unit and has no effect. In the tame layer E=1 the formula is f times the indicator l<=c_O.

For a wild shell which is shallow in #396, k=E*c_O, so every layer has even dimension (E even). For a deep shell k=E*T_h+lambda*p^(h-1), with 0<lambda<p-1. All complete layers are even and the only possible odd layer is l=T_h+1, present iff f*lambda is odd. Identity orbit included for wild conductors; it is omitted for the tame product. Hence for B=D,

    v_p(J_D)= # {l>=1 : beta(l)+omega(l)=1 mod 2},
    beta(l)=sum_{O nonidentity} f_O * 1_{c_O>=l} mod 2,
    omega(l)=sum_{O,h deep} f_O*lambda_O*1_{l=T_h(O)+1} mod 2.

This retains the actual locations of the wild parity contributions instead of merely their total W in #396. Nonidentity shell locations are e+a-2h+3, identity locations e+a-2h+2; all locations are distinct across h and the two types (different orbits at the same nonidentity shell can cancel). Tame filtration #391 gives beta. For B a subset, retain precisely its conductors. At p>n there are no wild layers and the formula is the direct tame Smith filtration; at p=2 use the general invariant-factor theorem, not the odd-p wild formula.

If all p<=n fail to witness, J_D is locally square at all those p by the global squareclass equality, including its normalized units, not just exponent parity. If J_D is nonsquare, some prime >n must have odd valuation under that assumption (positive J_D). This is still conditional on J_D nonsquare; neither the layer count nor the bound by exp(C_D) forces it. No use of Dirichlet/Chebotarev to assume the missing nontrivial character.

## 3. Strict actual compression, independent checks

At hard n=10041²=100821681, p=11, e=7, m=5, p does not divide n. Independently reducing X^n-1 modulo H_5 gives gcd(H_5,X^n-1)=X²+X+1, a single nonsplit orbit of order 3. The sparse normalized A'=11^7 F_n evaluates modulo 121 and Phi_3 to 99+55X. Both coefficients are divisible by 11 and not both by 121, hence c=1. Therefore the only nonzero Smith layer at 11 in all conductors is b_3(1)=2. The exact #397 energy has valuation 4; J_D has valuation 0. This is strict compression on the actual group, not an abstract profile. Credit #354 for the prior degree/witness; this does not newly solve that degree. The proof does not claim the full huge integer J_D has been computed.

Independent local Python 3/SymPy verification: 3000 random Smith profiles compared by exhaustive cuts and alternating suffixes; 2080 wild-shell parameter cells; exact modular gcd and quotient evaluation for the actual hard control. A direct full integer SNF attempt on small degrees timed out and is not evidence. Lean 4.36.0 now compiles `Yamamura.Research.ActualSmithInvariantQuotient`: kernel-checked even/odd layer-square arithmetic plus exact strict hard compression dimensions and replay dimensions. Global invariant-factor theorem, finite-group/Smith computation, DVR/wild-shell layer bridge, actual norm squareclass transfer, and concrete modular application remain unformalized. Local verification: PASS exact Python/SymPy checker (3000 Smith profiles, 2080 wild-shell cells, actual hard modular control at `n=10041^2`); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft.

Remaining mathematical obligation: establish J_D nonsquare uniformly for actual harmonic critical-value groups; e.g. find an odd layer count at some prime or a non-square global interval for the smaller representative. Even positive exponent bound does not exclude J_D=1 or a square >1. No new hard degrees excluded and no universal selection claimed. This reduces the size of the global representative, not the logical difficulty of the remaining nonsquareness obligation. No Target/Result/graph/STATUS/workflow changes.

Next commands:
    python3 Yamamura/Research/check_actual_smith_invariant_quotient.py
    lake exe cache get
    lake env lean Yamamura/Research/ActualSmithInvariantQuotient.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First formal goal: compile the elementary lemmas, then prove the invariant factor suffix identity, the fourth-power quotient, and the actual local DVR layer bridge. First mathematical goal remains the pointwise existence of an odd layer count for some p, or an independent nonsquare proof of J_D.

## Lean verification status

`Yamamura.Research.ActualSmithInvariantQuotient` now compiles under Lean 4.36 and is kernel-checked: even layers are `4t`-squares and odd layers are `1+4t`-squares with nonnegative t (mod-4 layer-class extraction). Registered as graph node `smith-invariant-quotient-input`. The global invariant-factor and DVR bridges remain unformalized.
