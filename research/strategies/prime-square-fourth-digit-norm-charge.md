# Prime-square fourth-digit orbit charge and forced upper square excess

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544902681), #235/#251/#253/#255/#256/#276/#283/#284/#301/#304/#305/#307/#308, and concurrent #309–#311. Role: mathematical research. Candidate prose proof; no complete prime-square proof. Credit #307 for the mod-q³ norm congruences and lower private-even constraint; #311 independently obtains a stronger relative norm congruence by trace/log methods. The distinct contribution here is the fourth-digit *individual* formulas and their connection to orbit-degree weighted common kernels, an exact residue and height constraint on the upper excess square, and forced nontrivial lift charges when the first Fermat quotient vanishes.

## 1. Exact individual fourth-digit norm formulas

Let q>=5 be prime, n=q², L=lcm(1,...,n), u=L/q², A=L F_n, R=Res(Phi_q,A), S=Res(Phi_(q²),A). Write H=sum_(j=1)^(q-1) 1/j in Z_(q). The proposed exact congruences are

    R/u^(q-1) = 1 + q²(q-1) + q(q-1)H  (mod q⁴),
    S/u^(q(q-1)) = 1 - q³                 (mod q⁴).

All denominators in these formulas are q-adic units. By Wolstenholme's elementary congruence H=0 mod q²: pair j and q-j to obtain H=-q sum_(j<= (q-1)/2) 1/j² mod q²; twice the half-sum is the full inverse-square sum, zero mod q because q-1 does not divide 2.

For the lower field K=Q(zeta_q), at a primitive root x, q²F_n(x)=1+qH+q²C(x), where C(X)=1+sum_(1<=k<n,q∤k) X^k/k. This is 1 modulo q². Expand the product of conjugates modulo q⁴: all products of two nonconstant perturbations vanish. Tr C=(q-1)-sum_(q∤k)1/k. Group k=r+qj with 1<=r<q, 0<=j<q; sum_j 1/(r+qj)=q/r mod q² since sum j is divisible by q. Thus the latter sum is qH=0 mod q². This gives the lower formula.

For the upper field E=Q(zeta_(q²)), put x=zeta_(q²), B=sum_(j=1)^(q-1) x^(qj)/j in K. Then q²F_n(x)=1+qB+q²C(x). The truncated q-adic logarithm through degree three is
    qB + q²(C-B²/2) + q³(B³/3-BC) mod q⁴.
For q>=5 higher terms of log(1+z) for z in q O_E lie in q⁴ O_E (k-v_q(k)>=4 for k>=4). The log of the norm is the trace. The trace of x^k is 0 for q∤k, -q for q|k but q²∤k, q(q-1) for q²|k. Consequently Tr_E B=-qH, Tr_E C=q(q-1). For B², put T=sum_(j=1)^(q-1) 1/[j(q-j)]=2H/q. The lower trace of B² is qT-H²=2H-H²; the upper trace multiplies by q. Thus q Tr_E B and q² Tr_E B² vanish mod q⁴. Tr_E B³ is divisible by q because B is in K. Tr_E BC=Tr_E B since every other monomial has exponent not divisible by q. Only q² Tr_E C=q³(q-1) survives. Exponentiate (the surviving log lies in q³): S/u^(q(q-1))=1-q³ mod q⁴. This is consistent with #311's stronger relative congruence V/U^q; it is not a priority claim for the trace/log approach. No assumption of GRH.

## 2. Orbit-weighted squarefree kernel and exact upper excess constraint

Use #253/#301/#305's actual upper support theorem: for every p|S, p is odd, p!=q, B_p=ord_q(p)=ord_(q²)(p), and B_p divides v_p(S). Let K be the ordinary positive squarefree kernel of R. Under the hypothetical global square (R S a rational square), K is also the squarefree kernel of S. In particular, every p|K must have B_p odd and satisfy the lift p^B_p=1 mod q². If this necessary filter fails, p itself is an actual odd-valuation witness (already #305).

Assuming the filter passes, compute solely from K the orbit-weighted kernel
    D_* = product_(p|K) p^B_p.
Under the global square hypothesis it divides S, and S=D_* E² for a positive odd integer E. To see this, at p|K the exponent v_p(S)-B_p is a nonnegative even multiple of B_p; elsewhere v_p(S) is even. At p|K the contribution to E has exponent a multiple of B_p. At p not dividing K, the contribution to E has exponent v_p(S)/2, an integer with 2(v_p(S)/2) a multiple of B_p, so its square is 1 mod q². Since q is odd prime, the only solutions of t²=1 mod q² are +/-1. Hence E=+/-1 mod q². More sharply, E>1 implies E>=2q²-1: the positive odd representatives of +/-1 have no element strictly between 1 and 2q²-1.

Set
    S0 = u^(q(q-1)) (1-q³) mod q⁴,
    gamma = ((S0 D_*^(-1) mod q⁴)-1)/q² mod q².
The division is well-defined: S0=1 mod q² by Fermat and D_*=1 mod q². Under squareness, E²=1+q² gamma mod q⁴, so
    E = +/-(1+q² (gamma/2 mod q²)) mod q⁴.
Proof: choose the sign with E=1 mod q² and square 1+q²t, giving 1+2q²t mod q⁴. Conversely these are the only two roots. Define m(q,K) as the smallest positive odd integer in those two classes modulo q⁴. Then
    S >= D_* m(q,K)^2
is a necessary pointwise height bound for a square discriminant. If gamma!=0, E>1 and the upper norm must have an even-valuation prime, or an odd-valuation prime with v_p(S)>=3B_p. Indeed, if every p|S has odd B_p and v_p(S)=B_p, then E=1. In particular if the upper norm is orbit-simple in exactly that sense and gamma!=0, the discriminant is nonsquare. This is an unconditional conditional criterion (the orbit-simple hypothesis is NOT proved). Unlike the ordinary square part, D_* and E remove the unavoidable B_p exponent from odd support. If gamma=0 and E>1, the new bound is E>=2q⁴-1. These conditions hold at each prime root individually, including hard-quarter exceptions, without averaging or changing the auxiliary norms. No assertion that the actual upper excess is small or orbit-simple for every root.

## 3. Nonzero lift-charge test, including vanishing first Fermat quotient

For each p|S define a_p=(p^B_p-1)/q² mod q² and k_p=v_p(S)/B_p. Multiplication in 1+q² Z/q⁴ gives the exact identity
    sum_(p|S) k_p a_p = (S0-1)/q² mod q².
Let A0,B0 be digits 0<=A0,B0<q of u^(q-1)=1+q A0+q² B0 mod q³. Expanding the binomial to q⁴ gives
    (S0-1)/q² = A0 + q(B0+(q-1)A0²/2-1) mod q².
Here (q-1)/2 is an integer. If A0=0 and B0!=1, the charge remains nonzero at the next digit: at least one p|S has k_p a_p!=0 mod q². This includes u^(q-1)=1 mod q³ (B0=0), where the sum is -q mod q². In general the depth of the forced charge term is v_q(k_p)+v_q(p^B_p-1)<=3. When A0!=0, at least one has depth exactly two and q∤k_p. The nonzero charge does not guarantee odd valuation: square factors can carry it. Under global squareness, subtract the charge of D_* to obtain gamma, which equals the contribution of E²; a nonzero gamma forces the upper excess described above. The lower first-quotient private-even condition of #307 is independent and still required when A0!=0.

## 4. Remaining mathematical obligations

The conditions are stricter than mod-q² Teichmuller membership but fully split large primes p>q² can realize arbitrary higher q-adic charge residues in their congruence classes, and even valuations are not excluded. A nonzero gamma alone does NOT give a rational nonsquare; q is odd so 2 is invertible in the charge group. The GRH mass lower bound in #301 for a nontrivial common kernel still requires a contrary actual large-common-support upper bound, and both factors could be squares. #283/#310's analytic constant gap is not closed. No universal proof, new finite coverage, or density claim. The first unresolved mathematical goal is to exclude the forced upper excess simultaneously with lower private even support for every residual q, or find a genuinely independent odd valuation/local witness. The exact conditions here specify what extra arithmetic information would suffice.

Verification: independent modular multiplication determinants of both actual normalized norms at q=5,7,11,13,17 (10 determinants) matched the fourth-digit formulas; Python 3 available, Lean/lake/elan not installed; git ls-remote DNS failure. Companion script replays these checks and exact orbit-charge arithmetic. Lean candidate only formalizes square-zero charge algebra, not the trace or actual norm support. Fresh checkout, cache, repository tests, Lean and verifier NOT RUN; draft per AGENTS.md. No Target, Result, graph, STATUS, route, workflow or verifier changes. First formal goal: q-local trace of monomials, then truncated logarithm and norm; square-zero charge lemma candidate in Yamamura/Research/PrimeSquareOrbitCharge.lean. Next: python3 Yamamura/Research/check_prime_square_orbit_charge.py; lake exe cache get; lake env lean Yamamura/Research/PrimeSquareOrbitCharge.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.

## Lean charge digit input

`Yamamura.Research.PrimeSquareOrbitCharge` compiled and kernel-replayed clean (abstract square-zero charge algebra). Additionally `Yamamura.Research.ChargeDigitInput` kernel-checks the depth-four instantiation: `(q²)² = 0` in `ZMod q⁴`, iterated charge powers `(1+ta)^n = 1+t(na)` in any square-zero ideal, and the signed square root shape `(1+ta)² = 1+tc` when `2a = c` (the `E = ±(1+q²γ/2)` algebra). The q-local monomial trace and truncated log norm identity remain unformalized.
