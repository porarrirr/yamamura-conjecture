# Alternating invariant-factor compression of the actual global squareclass

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550158766)), #373/#386/#391/#396/#397, #248/#283/#323/#338/#342/#395. Mathematical research, exploration. Main base 00c744462ecc6345bdaab4d24841d3acf07b9029. Latest metadata reviewed through #400. Credit #397 for conductor-cut energy and the mod-four odd-layer congruence; #396 for the fractional wild valuation theorem. The delta is a simultaneous optimal cut after global invariant-factor regrouping, a smaller actual squareclass integer dividing an explicit polynomial inverse denominator, and an exact wild-layer input to that integer. This does not prove universal witness existence.

## 1. Actual groups and a global cut independent of p

Fix odd n>1, L=lcm(1,...,n), A=L F_n, G_n=(X^n-1)/(X-1), D={d>1:d|n}. Put C_d=Z[X]/(Phi_d,A), R_d=|C_d|, P=prod R_d. Nonvanishing follows from A reducing to a monomial modulo 2, so the R_d are positive odd integers. For any odd square n the derivative F_n'=G_n and resultant formula give disc(F_n)=n L^(1-n) P, hence the same rational squareclass.

For a nonempty B subset D, set C_B=direct sum C_d (d in B) and let its invariant factors be 1<=a_1|...|a_h; a_0=1 and t_i=a_i/a_(i-1). Trivial factors may be included. Define

    O_B = prod_(h-i+1 odd) t_i
        = a_h a_(h-2) ... / (a_(h-1) a_(h-3) ...),
    T_B = a_h = exponent(C_B).

**Theorem 1.** O_B is a positive integer, O_B|T_B, and prod_(d in B) R_d / O_B is an integer square. If E_B is the exact conductor-cut energy of #397, then O_B|E_B and E_B/O_B is an integer fourth power. Thus O_B is a squareclass representative no larger than E_B or the exponent.

Proof: P_B=prod_i t_i^(h-i+1), T_B=prod_i t_i, giving the first assertions. For any prime p the total Smith layer b(k)=sum_d dim_Fp(p^(k-1)C_d/p^k C_d) is the number of invariant factors divisible by p^k. These form a prefix in descending invariant-factor order. Assign alternating +,-,+,-,... signs in that single global order. The signed sum on every prime and every layer is exactly b(k) mod 2, equal to 0 or 1. No other signed sum of b(k) terms can have a smaller squared value. Hence this ONE cut simultaneously attains the absolute lower bound sum_k (b(k) mod 2) at every p, even though #397's conductor cuts may require different maximizing cuts at different p. Equivalently v_p(O_B)=#{k:b(k) odd}. Any conductor cut has squared-layer energy congruent to that count mod 4 and at least that count (an odd signed layer gives an odd square, an even one an even square). Take the primewise minimum as in #397. This proves E_B/O_B is a fourth power. Note that the invariant-factor regrouping does not assert an optimal cut on the original conductor vertices.

For any partition into B_i, the layer parity for B is the XOR of those for B_i. Therefore O_B divides prod O_(B_i) with integer square quotient. The proof also gives a factorization-free way to assemble the invariant factors from the separate actual C_d: the replacement of any two cyclic orders u,v by gcd(u,v),lcm(u,v) preserves the group, and the usual selection sort using these comparators orders every primewise valuation list simultaneously.

## 2. Polynomial inverse denominator bound

For each d let T_d be the least positive integer clearing all coefficients of A^(-1) modulo Phi_d over Q. Let T=lcm_d T_d, and let J be the least positive integer clearing the coefficients of A^(-1) modulo G_n over Q. The inverses exist by nonvanishing. Then

    O_D | T | J | n T.

Proof: T_d is exactly the exponent of C_d. In fact an integer m annihilates the quotient iff m*1 belongs to (A) in Z[X]/Phi_d, since 1 generates the quotient as an algebra; equivalently the unique reduced representative of m/A has integral coefficients. The exponent of a direct sum is the lcm, so T=T_D. Reduction of an integral inverse modulo G_n modulo every Phi_d proves T|J. Conversely for each d choose an integral polynomial B_d representing T/A modulo Phi_d. Define the rational idempotent
    e_d(X)=1/n sum_(j=0)^(n-1) c_d(j) X^j,
where c_d(j)=sum_(z primitive d) z^(-j) is an integer Ramanujan sum (Galois invariant algebraic integer). At an n-th root w the geometric sum shows e_d(w)=1 if its exact order is d and 0 otherwise. Thus sum_d n e_d B_d is integral and evaluates to n T/A at every nonidentity n-th root. Reducing by the monic G_n proves J|nT. This also proves v_p(J)=v_p(T) for p not dividing n, particularly every p>n. No estimate on the magnitude of J is claimed.

The global proof obligation can consequently use the smaller O_D, whose only possible prime support lies in the denominator J of one actual inverse. If every prime <=n is locally square then the <=n part of O_D is an integer square. A nonsquare >n part would furnish an odd valuation witness p>n dividing J. In particular, if that part is a nontrivial divisor of a squarefree >n part of J, it furnishes such a witness. The needed nontriviality or square-gap estimate is not proved. Neither O_D|J nor J>1 suffices to infer nonsquareness.

## 3. Exact link to the wild depth theorem (#396)

For p odd dividing n, use a=v_p(n), e=floor(log_p n), r=n/p^a and p^e F_n as in #396. This normalization differs from A by a p-unit and gives the same local quotients. For each tame Frobenius orbit O of degree f and tame depth c, the nonidentity tame conductor contributes f to each layer k<=c. For the identity tame orbit there is no j=0 contribution. For wild shell j>=1 write h_j=(p-1)p^(j-1), and let T_j and lambda be the thresholds/digits of #396. The exact DVR ideal length l is h_j*c if c<=T_j, and h_j*T_j+lambda*p^(j-1) if c>T_j.

In a DVR of ramification h_j and residue degree f, the quotient by the l-th uniformizer ideal has Smith layer
    f min(h_j,max(0,l-h_j(k-1))).
Indeed its p^(k-1) and p^k multiples are the corresponding uniformizer ideals, so the difference of their lengths gives this dimension. Consequently in a shallow shell every layer is even; a deep shell contributes parity f*lambda only at k=T_j+1. For nonidentity tame orbits these indices have parity e+a+3; for identity they have parity e+a+2. The two wild sectors can therefore be added to the tame layer parity array without any wild matrix or enumeration of p-power roots. Applying Theorem 1 gives v_p(O_D) as the Hamming weight of that parity array, rather than merely the mod-two parity in #396. This deduction is conditional on the paper theorem #396; the finite group and inverse denominator theorems above are independent of it.

The normalized unit character in #396 equals that of O_D because P/O_D is an integer square. If all local witnesses disappear then both that unit character and v_p(O_D) mod 2 vanish, but a positive even v_p(O_D) is still possible. The alternating cut is not a proof that some odd layer count is odd. No all-even exclusion or new degree coverage is claimed.

## Verification and handoff

Python 3.13.5 / SymPy 1.14.0 exact standalone replay PASS: 300 synthetic finite abelian group controls, and actual harmonic multiplication matrices for n=9,15,21,25. For each conductor, compare Smith products with independent integer resultant and determinant, and compare the exponent with rational polynomial inverse denominators. Check the global J divisibility and fourth-power compression. For the hard square n=25, (digits(P,O,E,T))=(250,247,253,249), E/O=31^4, T/O=31, J/T=1, and O is nonsquare. This is strict compression of actual integers at an already covered degree, not a newly proved degree. Initial broad Smith run including n=49 exceeded a 15 s timeout; no assertion about that computation. Wild layer deduction was not independently numerically replayed.

Lean 4.36.0 now contains `Yamamura.Research.AlternatingInvariantCompression`: kernel-reduced exact hard-degree `n=25` controls for the fourth-power compression `E/O=31^4`, inverse-exponent compression `T/O=31`, equality of the displayed global inverse control, and the modulo-7 nonsquare-residue certificate for `O`. Finite abelian invariant-factor decomposition, alternating prefix parity, gcd/lcm sorting, the polynomial idempotent denominator bound, the proof that residue class 5 modulo 7 excludes every integer square, and actual Smith/resultant bridges remain unformalized. Local verification: PASS 300 synthetic exact groups and actual `n=9,15,21,25`; PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). Draft under AGENTS.md. First remaining formal goal: finite abelian invariant factor decomposition and alternating prefix parity, followed by the polynomial idempotent denominator bound. First mathematical gap: rule out O_D square for every residual hard degree (or force an odd >n prime support or a small-prime negative unit). The above compression is not a solution of that gap.

Replay: python3 Yamamura/Research/check_alternating_smith.py; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Fixed Target/Result/proof graph/STATUS/route/workflow/verifier unchanged.

## Lean verification status

`Yamamura.Research.AlternatingInvariantCompression` now compiles under Lean 4.36 and is kernel-checked: the exact hard n=25 certificates — `E = O·31⁴` (fourth-power compression), `T = O·31` (inverse exponent compression), the mod-7 nonresidue obstruction `O%7=5` with full square-class table, and the divisibility chain. Registered as graph node `alternating-invariant-compression-input`. Invariant-factor decomposition, alternating prefix parity, and the inverse denominator bound remain unformalized.
