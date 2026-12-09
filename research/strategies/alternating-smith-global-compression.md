# Alternating invariant-factor compression of the actual critical product

Refs #1 (target, exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550172706), #202/#248/#283/#354/#368/#372/#373/#378/#384/#387/#388/#391/#392/#396/#397. Primary role: mathematical research. Latest PR metadata checked through #399. #373 supplies the local Smith identity, #396 the candidate all-depth ramified formula, #397 the global cut energy. The invariant-factor identity itself is elementary standard Smith theory; the delta is its application to the actual harmonic conductor modules, the strict fourth-power improvement over the cut energy, the annihilator comparison, and the ramified layer interface. This is not a universal exclusion or a new degree frontier.

## 1. A canonical smaller global integer

Fix odd n>1, L=lcm(1,...,n), A=L F_n, G_n=(X^n-1)/(X-1), D={d>1:d|n}. For nonempty B subset D, set C_B=direct sum over d in B of Z[zeta_d]/(A(zeta_d)). All are finite, since the actual critical values are nonzero (see #151/#341); their orders are positive R_d. Write the Smith invariant factors, including ones, in divisibility order a_1|...|a_t, where t=sum phi(d) is even. Define

    Q_B = product_(i=1..t/2) (a_(2i)/a_(2i-1)).

The ratios are integers. Unconditionally,

    product_(d in B) R_d = Q_B (product_i a_(2i-1))^2,
    Q_B | a_t = exp(C_B).

The last divisibility follows because Q_B uses a subset of the adjacent ratios whose full product is a_t/a_1. Thus the discriminant of an odd square degree has exactly the squareclass of Q_D, since disc(F_n)=n Res(G_n,F_n) for n=1 mod 4 and L^(n-1) is square.

At each p let b_d(j)=dim_Fp(p^(j-1)C_d/p^j C_d). Put o_B(p)=# {j>=1 : sum_(d in B) b_d(j) is odd}. The elementary divisors at p are the sorted depths v_p(a_i). The intervals v_p(a_(2i-1)) < j <= v_p(a_(2i)) are exactly the odd total Smith layers, disjoint even when some endpoints coincide. Hence

    v_p(Q_B)=o_B(p).

In #397 notation E_B=H_B/L_B^4, every signed cut energy has valuation sum_j (sum_d epsilon_d b_d(j))^2. At each layer that square is at least its parity and congruent to that parity modulo 4. Taking a minimum over cuts preserves the congruence. Therefore

    Q_B | E_B,  E_B/Q_B is an integer fourth power.

This removes same-conductor multiplicities as well as inter-conductor cancellation; a single conductor with layer size 2 already shows why the old constant-sign cut cannot achieve the layerwise parity minimum. It is a strictly smaller actual representative, not merely an inequality for an abstract cancellation matrix. Q_B is computed by Smith normal form of the actual integral multiplication matrices, with gcd/lcm sorting of the combined diagonals; no prime factorization or enumeration of 2^|B| cuts is needed (the matrices and entries can still be large). This is not a claimed polynomial bit-complexity bound.

For any partition B=disjoint union B_i, layerwise parity gives o_B(p)<=sum_i o_(B_i)(p), with even difference. Consequently Q_B divides product_i Q_(B_i), and the quotient is an integer square. In particular Q_B divides the lcm of the actual individual group exponents, even for arbitrarily many conductors.

## 2. An actual single critical-quotient annihilator bound

Let R=Z[X]/(G_n), S=direct product of Z[zeta_d] over D. Evaluation is an injection R->S, rationally an isomorphism. It has cokernel killed by n: for each d|n the rational Fourier projector

    e_d(X) = (1/n) sum_(k=0..n-1) c_d(k) X^k,
    c_d(k) = sum_(ord(z)=d) z^(-k) in Z

has value 1 at roots of exact order d and 0 at every other nth root. (Expand and sum the geometric progression.) For a tuple of integral polynomial representatives b_d, the integral polynomial sum_d n e_d b_d has value n times that tuple. The omitted d=1 component is harmless. Thus nS lies in R.

Let M be the exponent of S/AS=C_D, and N the exponent of R/AR. The maps R/AR -> each conductor quotient are surjective, so M|N. For any x in R, Mx=A y for y in S; multiplying by n gives nMx=A(ny) in AR. Hence

    M | N | n M,   Q_D | M | N.

The integer N is the positive generator of (A,G_n) intersect Z, because the additive exponent of a ring with identity equals the additive order of its identity. Equivalently N is the least common denominator of the coefficients of the inverse of A in Q[X]/(G_n) in its standard power basis. This gives a global bound for the compressed actual integer using one Bezout inverse, not a synchronization surrogate or an independent-column hypothesis. At primes not dividing n, the two exponents agree. It is not shown that N or Q_D is small enough to close a square gap.

## 3. Connection with all-depth wild valuations

This section uses the paper-level formula of #396; no independent proof or formal promotion of that formula is claimed. Fix an odd p, write a=v_p(n), r=n/p^a, e=floor(log_p n), and use A_p=p^e F_n in the local ring. Its unit scalar difference from A does not affect the modules. Tame Frobenius orbits O in mu_r have degree f_O and integer c_O=v(A_p(z)). For wild primitive order p^j put E_j=(p-1)p^(j-1). The orbit corresponds to a DVR with residue degree f_O, ramification index E_j, and quotient by an element of integral uniformizer depth k=E_j v(A_p(z xi)).

For an arbitrary such DVR, the Smith layer at index h is f_O min(E_j,max(0,k-E_j(h-1))) (successive powers of p correspond to E_j powers of a uniformizer). If c_O<=T_j(O), #396 gives k=E_j c_O and every layer is even. Otherwise k=E_j T_j(O)+lambda(O) p^(j-1). Thus the only potentially odd layer is h=T_j(O)+1, of parity f_O lambda(O). Tame j=0 contributes f_O for h<=c_O, except O=1 which does not appear in the critical product. Summing all the actual local components,

    B_p(h) = sum_(O != 1) f_O [h<=c_O]
             + sum_O sum_(1<=j<=a) f_O lambda(O)
                   [c_O>T_j(O)] [h=T_j(O)+1]  (mod 2),
    v_p(Q_D) = sum_(h>=1) (B_p(h) mod 2).

Here T_j=e+a-2j+2 for nonidentity, e+a-2j+1 for identity. The nonidentity spikes have layer parity e+a+1 mod 2 and identity spikes the opposite parity e+a mod 2. The lambda values are those in #396. This is the direct bridge from its wild depth formula and the tame filtrations to the smaller global integer, without taking a cut or summing full wild determinants. The sum modulo 2 recovers #396's valuation parity; the unit character of its tame product is still required for its local test. The unconditional Smith theorem in section 1 does not depend on #396.

## 4. A pointwise size obstruction if all small local witnesses disappear

Let K be the positive squarefree kernel of Q_D for a fixed odd square n in the hard quarter. If its discriminant is square in Q_p for every prime p<=n, then either K=1 or

    K > (n+1)^2,  and consequently Q_D >= K > (n+1)^2, N > (n+1)^2.

Proof: every prime divisor of K exceeds n, K=1 mod 8 from p=2, and quadratic reciprocity gives chi_K(m)=1 for every 1<=m<=n, where chi_K is the real Jacobi character modulo K. It is even and nonprincipal if K>1. If K<(n+1)^2, fix any unit u modulo K and place the n+1 distinct residues 0,u,...,nu on the circle of circumference K. A shortest cyclic gap g satisfies 1<=g<=floor(K/(n+1))<=n. Also g=(i-j)u mod K for distinct indices between 0 and n. Both g and |i-j| are coprime to K and at most n. Thus chi_K(u)=1 since chi_K is even, contradiction. Equality K=(n+1)^2 is impossible for a nontrivial squarefree K. This argument is elementary, pointwise and unconditional, independent of density or moving-degree prime distribution.

In particular if Q_D is nonsquare and Q_D<=(n+1)^2, an actual witness p<=n exists. More generally any bound N<=(n+1)^2 would rule out the nontrivial-kernel small-prime-escape case. This is a necessary size condition for escape, not a proof of nonsquareness or a bound on N. K=1 is precisely the unresolved global square case. No claim of novelty for the elementary least-nonresidue argument in isolation.

## 5. Strict actual control and independent computation

For hard n=115^2=13225, p=11, e=3, m=9, p does not divide n. Mod p the singular roots of p^e F_n are those of H_9. The gcd of H_9 with X^n-1 in F_11[X] is X^2-X+5=(X-3)(X-9). Both roots have exact order 5 and the other conductor components are units. Their order-five lifts modulo 11^3 are 124 and 735; direct denominator-stripped evaluation of the original polynomial gives 1023 and 242 modulo 1331, hence exact depths 1 and 2. Thus b_5=(2,1) and all other b_d=0. #397 gives v_11(E_D)=5, while v_11(Q_D)=1. The improvement is a genuine factor 11^4 at this actual degree, not an abstract profile only. This already lies within existing coverage; no new solved degree is claimed.

Executed standalone Python 3.13.5/SymPy 1.14.0 checker: 8,000 three-block profile controls, 64,000 signed cuts, two full exact integer Smith/resultant computations (n=9,25), and the full modular gcd plus direct actual root evaluations for n=13225. PASS. An exploratory full Smith calculation at n=49 exceeded the 20-second local command limit; no claim of a fast large-degree algorithm. The checker in this branch is a transcription of the executed code. The candidate Lean file covers only elementary alternating-depth identities.

Lean 4.36.0 now compiles `Yamamura.Research.AlternatingSmith`: kernel-checked alternating-depth recursion/parity/bounds plus exact strict compression dimensions and replay dimensions. Actual Smith invariant-factor quotient, Ramanujan projectors, cyclotomic block module structure, norm squareclass transfer, cyclic-gap reciprocity, and concrete modular root/depth application remain unformalized. Local verification: PASS exact Python/SymPy checker (8,000 profiles/64,000 cuts, full actual integer Smith controls at `n=9,25`, strict modular compression at hard `n=13225`); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md. No Target/Result/graph/STATUS/route/workflow/verifier edits. Reproduction:

    python3 Yamamura/Research/check_alternating_smith.py
    lake exe cache get
    lake env lean Yamamura/Research/AlternatingSmith.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First mathematical gap: prove Q_D nonsquare for every prescribed hard degree (or derive an independent upper/lower square-gap contradiction), especially K=1; a bound on Q_D or its annihilator alone cannot rule out Q_D being a square. The #323/#338/#342 escape mechanisms are not defeated. No universal proof or unconditional reduction of the residual degree set is claimed. First formal goal: compile the elementary list lemma then formalize the actual Smith quotient, Ramanujan projectors, and bridge to #396's unverified local-field argument.

## Lean verification status

`Yamamura.Research.AlternatingSmith` now compiles under Lean 4.36 and is kernel-checked: alternating depth sums are even-correctable (`sum − altDepth = 2k`) and bounded (`0 ≤ altDepth ≤ head`) for descending nonnegative depth lists — the elementary alternating invariant-factor depth algebra. Registered as graph node `alternating-smith-depth-input`. Actual Smith quotients, Ramanujan projectors, and uniform nonsquareness remain unformalized.
