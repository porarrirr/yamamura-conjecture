# Alternating invariant-factor compression of the actual cyclotomic squareclass

Refs #1 (scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550129076), #202/#248/#283/#323/#338/#342/#373/#378/#384/#387/#388/#391/#392/#396/#397/#398/#399/#400. Primary role: mathematical research. Latest PR metadata checked through #400. Credit #373 for Smith-layer tensor identity, #397 for maximum-cut energy and mod-four congruence, #396 for the proposed exact wild valuation formula, and #400 for the concurrent ninth-band depth classification. This is a strictly stronger exact compression of actual arithmetic data, NOT a universal witness theorem, new solved degree, or closure of the target.

## 1. Unconditional mathematical theorem

Let n>1 be odd, L=lcm(1,...,n), A=L F_n, D={d>1:d|n}. For a nonempty B subset D, let C_B=direct sum_{d in B} Z[zeta_d]/(A(zeta_d)). All these are finite (nonvanishing of A at roots follows, for example, by reduction at 2: L F_n mod 2 is the monomial X^(2^floor(log_2 n)), a unit at an odd-order root). Let a_1|...|a_N be its positive integral Smith invariant factors, padding by ones to N=sum_{d in B} phi(d), which is even. Define

    K_B = product_{i=1}^{N/2} (a_{2i}/a_{2i-1}).

Every ratio is an integer. If P_B=product_{d in B} R_d=|C_B|, then

    P_B = K_B (product_{i odd} a_i)^2,
    a_N/K_B = a_1 product_{i=1}^{N/2-1} (a_{2i+1}/a_{2i}).

Thus K_B divides both P_B and the exponent a_N of the actual direct-sum group. It represents the exact rational squareclass of P_B. For B=D and odd square n, the discriminant prefactor is a square: Res(G_n,A)=P_D with G_n=(X^n-1)/(X-1), and disc(F_n)=(-1)^(n(n-1)/2)n P_D/L^(n-1). The sign is positive for an odd square and the remaining factors are squares.

For a prime p let b_B(j)=dim_Fp(p^(j-1) C_B/p^j C_B), and let o_B(p)=number of j>=1 with b_B(j) odd. Write t_i=v_p(a_i), t_0=0. For t_{i-1}<j<=t_i, b_B(j)=N-i+1. Since N is even, it is odd exactly when i is even. Hence

    v_p(K_B)=sum_{i even}(t_i-t_{i-1})=o_B(p).

For each cut of B with signs epsilon_d, #397's exact cut energy has p-valuation sum_j (sum_d epsilon_d b_d(j))^2. Each summand is nonnegative and is congruent modulo 4 to b_B(j) mod 2. The minimum over cuts therefore satisfies

    v_p(E_B)>=o_B(p),  v_p(E_B) = o_B(p) mod 4.

Consequently E_B/K_B is a positive integral fourth power, even when every column has even total valuation. This statement uses the exact actual tensor indices of #397, not enlarged collision indices. It follows that K_B divides gcd(E_B,a_N), and testing K_B for a square is exactly equivalent to testing P_B or E_B. A single integral Smith decomposition of the block diagonal multiplication matrix computes K_B without factoring primes or enumerating the exponentially many cuts. It is not claimed that this is always faster than a resultant algorithm.

The exponent bound is independent of the chosen cut and also independent of p. In particular an integer annihilator h of C_B satisfies K_B|h. The smallest positive such integer is a_N. This allows future estimates on integral Bezout/annihilator identities to bound the actual squareclass representative, not only the much larger norm product.

For any partition B=disjoint union B_i, b_B(j)=sum_i b_{B_i}(j). Therefore o_B(p)<=sum_i o_{B_i}(p) with equality mod 2; thus product_i K_{B_i}/K_B is an integral square. Unlike a conductor cut, this compression permits optimal cancellation independently at every Smith layer.

## 2. Exact interface with the local calculation

The following interface assumes the paper local valuations in #396, not their uncompleted Lean bridge. For a prime p, tame Frobenius orbit of degree f, and primitive wild layer j, put E=(p-1)p^(j-1), c=v(A(z)), T=T_j(z) and lambda as in #396. Here normalization by L/p^e is a p-adic unit. The local quotient is a DVR quotient by a uniformizer power of length

    t = E*c if c<=T,
    t = E*T+lambda*p^(j-1) otherwise.

Its contribution to the l-th global Smith layer is exactly f*min(E,max(0,t-E*(l-1))) by #373's DVR formula. Tame layer contributions are f*1_{l<=c}. As E is even and lambda<p-1, a shallow wild orbit contributes even layers, while a deep wild orbit contributes only f*lambda mod 2 at l=T+1 (all earlier complete layers even). Include identity tame orbit only through its wild conductors; omit the conductor 1. Summing these contributions mod 2 for each l yields the complete layer-parity sequence whose number of ones is v_p(K_D). This connects the local wild/tame formulas to the new global representative without choosing one cut per p. The unit character of K_D is exactly that of the true discriminant because their ratio is a rational square. For p>n the same invariant-factor theorem applies directly, without a band constraint.

This gives an explicit global arithmetic obligation: show that the alternating actual invariant-factor ratio K_D is not an integer square, or force a nonsquare local class of it at some moving prime. Neither positivity nor K_D dividing the annihilator proves this. If every local parity vanishes and every normalized unit character is positive, this interface alone gives no contradiction. In particular E_B/K_B being a fourth power does not eliminate K_B=1 or K_B a larger square.

## 3. Independent exact arithmetic

Executed Python 3.13/SymPy 1.13+ (see replay): full integer cyclotomic multiplication matrices and independent determinants, their block Smith decomposition and all cuts at n=9 and n=25. At n=25 the norm product has 250 decimal digits, E_D 253 and K_D 247; E_D/K_D is exactly a fourth power and K_D divides the largest invariant factor. An attempt at full n=49 Smith computation exceeded a 10-second test limit; not counted as passed.

At genuine hard n=13225=115^2, p=11, e=3, m=9, the exact gcd of H_9 and X^n-1 over F_11 is X^2-X+5, whose roots 3,9 both have order 5. Their unique fifth-root lifts modulo 1331 are 124,735, and 11^3 F_n evaluates to 1023,242 respectively, giving exact depths 1,2. All other conductor quotients are 11-units. Independent reduction to a polynomial in the fifth-root variable and a resultant modulo 14641 gives 3993=3*1331. Therefore b_5=(2,1), all other profiles zero, v_11(E_D)=5 and v_11(K_D)=1. This is a strict actual compression, not just an abstract profile. The odd valuation is a known-type ninth-band witness (#400) at a degree already covered by #250, not new degree coverage.

The checker also tests 1000 exact nonincreasing profile cases and every cut, independently computing the layer count and fourth-power exponent difference. No large full norm at n=13225 was computed.

## 4. Verification and remaining obligation

Mathematical theorem in section 1 is proved in prose; section 2 is conditional on the unformalized #396 local formula. Lean 4.36.0 now compiles `Yamamura.Research.AlternatingSmithCompression`: kernel-checked exponent parity decomposition, adjacent pair-square arithmetic, quotient divisibility, exact strict hard compression dimensions, and replay dimensions. Smith invariant-factor decomposition, exterior/module squareclass bridge, fourth-power energy quotient, cyclotomic local-field bridge, and concrete root-lift valuation transfer remain unformalized. Local verification: PASS exact Python/SymPy checker (full integer controls at `n=9,25`, 1000 profiles, strict hard `n=13225,p=11` compression `5` to `1`); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md. No Target, Result, proof graph, STATUS, route, workflows or verifier changes.

First formal goal: compile AlternatingSmithCompression.lean; then formalize the integral invariant-factor decomposition and alternating quotient identity for the actual cyclotomic modules. First mathematical gap: derive a uniform non-square bound or explicit global contradiction for K_D when all small-prime tests fail. No universal exclusion, GRH claim, or advance of the degree frontier is asserted. The refinement does not solve the requested existence problem.

Replay:
    python3 Yamamura/Research/check_alternating_smith_compression.py
    lake exe cache get
    lake env lean Yamamura/Research/AlternatingSmithCompression.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.AlternatingSmithCompression` now compiles under Lean 4.36 and is kernel-checked: parity power decomposition `a^k = a^(k%2)·(a^(k/2))²` (squareclass extraction core), pair compression `a(ab)=b·a²`, and quotient divisibility. Registered as graph node `alternating-smith-input`. The integral cyclotomic Smith-module bridge and layer counting remain unformalized.
