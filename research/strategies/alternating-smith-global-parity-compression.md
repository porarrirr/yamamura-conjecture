# Global alternating Smith compression of the actual harmonic norms

Refs #1 (target, exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550208158), #202/#248/#283/#354/#368/#372/#378/#384/#387/#388/#391/#392/#396/#397. Primary role: mathematical research. Main base 00c744462ecc6345bdaab4d24841d3acf07b9029. Latest PR metadata reviewed through #401. Credit #373 for Smith tensor lengths, #397 for max-cut energy and its mod-four identity, #396 for all-depth wild shell valuations. This is a strict global compression, not a proof of universal witness selection.

## 1. Actual finite modules and alternating invariant factors

Fix odd n=s^2>1, L=lcm(1,...,n), A=L F_n, and D={d>1:d|n}. Put C_d=Z[X]/(Phi_d,A), R_d=|C_d|. A reduces to a monomial modulo 2, so all R_d are odd and nonzero; complex conjugation pairs give positive resultants. By the discriminant-resultant identity disc(F_n)=n L^(-(n-1)) prod_D R_d; the prefactor is a rational square.

For any nonempty B subset D, let C_B be the additive direct sum of these *actual* C_d. Take its Smith invariant factors t_1|...|t_r, padding with 1 at the beginning to make r even. Define the positive integer

    O_B = prod_(i=1)^(r/2) (t_(2i)/t_(2i-1)).

At each prime p write b_d(j)=dim_Fp(p^(j-1)C_d/p^j C_d), b_B(j)=sum_d b_d(j), and o_B(p)=# {j>=1: b_B(j) odd}.

**Theorem 1.** v_p(O_B)=o_B(p) exactly. O_B divides exp(C_B)=t_r, divides prod_B R_d with integer square quotient, and has exactly the same rational squareclass as prod_B R_d. Furthermore, for the max-cut integer E_B of #397,

    O_B | E_B,    E_B/O_B is an integer fourth power.

In fact O_B divides every signed cut energy E_B(S) with fourth-power quotient.

Proof. For any p let a_i=v_p(t_i); these are nondecreasing. The layers with b_B(j) odd are precisely the disjoint integer intervals (a_(2i-1),a_(2i)]. Their total length is v_p(O_B); it is at most a_r. The quotient prod_B R_d/O_B equals (prod_i t_(2i-1))^2 explicitly. The #397 tensor identity, or its direct derivation by expanding squared signed sums of layer ranks, gives v_p(E_B(S))=sum_j z_j^2 with z_j=sum_(d in S)b_d(j)-sum_(d in B minus S)b_d(j). Each z_j^2 is congruent to 1 or 0 mod 4 according as b_B(j) is odd or even, and is at least that residue. Hence v_p(E_B(S))-o_B(p) is nonnegative and divisible by four. Taking the minimum over cuts separately at each p preserves these two properties. This proves the claim. No prime factorization, ramification assumption or approximation is involved.

One need not enumerate cuts or construct tensors to compute O_B. Compute the individual integral multiplication matrices of A mod Phi_d, their Smith factors, concatenate, and sort using the comparator (u,v)->(gcd(u,v),lcm(u,v)). An ordinary fixed comparison sorting network sorts valuations at all primes simultaneously, so it gives the invariant factors of the direct sum. This is factorization-free (not a complexity claim on Smith matrix computation). The bound by the exponent is independent of the number of cuts.

## 2. Exact cross-block parity-layer cancellation

For disjoint nonempty B,C take their paired invariant-factor endpoints (l_i,u_i) and (l'_k,u'_k), as above, and define

    J_BC = prod_(i,k) gcd(u_i,u'_k) /
                        gcd(gcd(u_i,u'_k),lcm(l_i,l'_k)),

where each displayed ratio is a positive integer. Then

    O_B O_C = O_(B union C) J_BC^2.

Proof. At p the valuation of each ratio is max(0,min(v_p(u_i),v_p(u'_k))-max(v_p(l_i),v_p(l'_k))), the length of the intersection of two odd-layer intervals. These intersections are disjoint. Odd layers of the combined module are exactly the symmetric difference of the two odd-layer sets, proving the identity. Iterate over any partition. This cancellation identity concerns odd *layer* sets, not the common odd-prime squarefree kernels of the norm factors, which can cancel across different layers. It does not assert that J_BC=1 prevents rational squareclass cancellation.

## 3. Connection to #396 and to above-degree witnesses

Conditional only on the paper-level local formula of #396 (not needed for Theorems 1-2), the exact O_D valuation at a ramified odd p can be computed without wild Smith matrices. Use a=v_p(n), r0=n/p^a and e=floor(log_p n). For each tame orbit O of degree f let c=v_p(p^e F_n(z)), and for wild exponent t=1,...,a let T_t and lambda be those of #396. Let phi_t=(p-1)p^(t-1).

The local quotient O_K[xi]/(A(z xi)) has uniformizer length phi_t*c if c<=T_t, or phi_t*T_t+lambda*p^(t-1) otherwise. For an unramified degree-f base, a DVR quotient of length k with ramification phi_t has Smith layer dimensions f*min(phi_t,max(0,k-phi_t*(j-1))) (#373). Consequently a shallow wild orbit has even dimension at every layer. A deep orbit has even dimensions except possibly at j=T_t+1, where its dimension modulo 2 is f*lambda modulo 2. This uses 0<lambda<p-1, and includes identity fibres at t>=1. Tame nonidentity orbits contribute f at each j<=c. Thus the local odd-layer set is the XOR of the tame depth intervals and the deep wild single-layer spikes with f*lambda odd; its cardinality, not just its parity, equals v_p(O_D). The normalized unit character of O_D is the same as that of the actual discriminant, hence the tame character of #396. This is a bridge from the exact local theory to the *global* compressed integer; it does not imply a nonempty odd-layer set of odd cardinality.

For a direct large-prime route let Q=O_D. Saturate away the primes <=n by repeatedly replacing Q by Q/gcd(Q,L) until gcd(Q,L)=1. Call the result Q_large. The process terminates and removes exactly the prime powers at p<=n, without factoring Q. If Q_large is not an integer square, there exists a prime p>n with odd v_p(disc(F_n)). If every p<=n is locally square, then Q_large square is equivalent to disc(F_n) square (the discriminant is positive). This exact criterion needs no bound on local search or prime distribution, but it does not prove Q_large nonsquare for every n. In particular the all-even branch remains possible in the current arguments. The missing mathematical obligation is a uniform actual square-gap bound or other contradiction forcing a nonsquare O_D (or Q_large under small-prime escape), not another fixed-prime computation.

## 4. Verification and handoff

Executed standalone Python 3.13.5 / SymPy arithmetic: 1,000 deterministic finite group profile controls of the identities, plus full actual integral multiplication matrices, Smith normal forms, independent determinants and polynomial resultants at n=9,15,25. Output columns n, E bit length, O bit length, fourth root of E/O, Q_large bit length:

    9 89 89 1 89
    15 281 233 4019 233
    25 840 820 31 817

At hard n=25 (k=4), E_D/O_D=31^4 is a strict *actual* compression; Q_large is nonsquare and p=751>25 has exact valuation one in both O_D and the independently computed critical product. This is a known covered degree; no new degree frontier or assertion that all small witnesses fail. Synthetic profiles only check the arithmetic identities, never substitute for actual norms. An exploratory SymPy Smith run at n=49 exceeded the 20-second cap and is not claimed. No new exhaustive finite coverage.

Lean 4.36.0 now contains `Yamamura.Research.AlternatingSmithGlobal`: kernel-reduced exact fourth-power compression identities at `n=9,15,25`, including the strict `31^4` compression at hard `n=25`, and exact one-time factorization/modular certificates showing valuation one at `p=751` in both the large compressed integer and total critical product. The alternating invariant-factor theorem over p-adic layer ranks, gcd/lcm sorting, Smith-matrix computation, saturation correctness, and the actual integral quotient bridge remain unformalized. Local verification: PASS 1000 arithmetic profiles and 3 actual degrees; PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). The first remaining formal goal is the alternating invariant-factor identity over p-adic layer ranks, then gcd/lcm sorting and the actual integral quotient bridge. No Target/Result/graph/STATUS/route/workflow/verifier changes. Draft per AGENTS.md.

Replay:
    python3 Yamamura/Research/check_alternating_smith_global.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The fourth-power compression is strictly stronger than the previous integer size bound. It does not close the universal witness existence obligation, exclude any previously unresolved degree, or solve the conjecture.

## Lean verification status

`Yamamura.Research.AlternatingSmithGlobal` now compiles under Lean 4.36 and is kernel-checked: exact fourth-power compression certificates `E = O·k⁴` at n = 9, 15 and hard n = 25 (`31⁴`), and exact one-time divisibility certificates at the witness prime 751 for the large and total products. Registered as graph node `alternating-smith-global-input`. The invariant-factor alternating interval identity, gcd/lcm sorting, finite-module bridge, and uniform nonsquareness remain unformalized.
