# Wild-conductor Smith prefix and deep collision residual

Refs #1 (scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549189911), #315/#323/#338/#340/#341/#342/#348/#365/#367 and concurrent #373/#374/#376. Primary role: mathematical research. Credit #373 for the exact ramified Smith tensor identity and #374 for the harmonic fibre congruence and shallow parity. The new delta is the **conductor-dependent full truncated Smith profile**, its quantitative deep odd-entry bound, and the prefix-subtracted tensor condition. No claim of priority on either ingredient.

## Setup
Fix arbitrary odd n>1, A=L F_n, L=lcm(1,...,n), and an odd prime p|n. Write E=floor(log_p n), a=v_p(n). For m|n prime to p (including m=1 as an auxiliary seed only), let C_m=Z_p[zeta_m]/(A(zeta_m)); set zeta_1=1. For j=0,...,a put d=m p^j, h_j=phi(p^j) (h_0=1), f_m=ord_m(p) (f_1=1). All actual R_d for d>1 are positive nonzero. The module C_d has length v_p(R_d), and write b_d(k)=dim_Fp(p^(k-1)C_d/p^k C_d), k>=1. The auxiliary C_1 is finite because A(1)>0; it is never included in P_n.

## Theorem 1 (exact full Smith prefix)
For j>=1 define t_j=E-j+1, which is positive. For every 1<=k<=t_j,
    C_(mp^j)/p^k C_(mp^j) ~= (C_m/p^k C_m)^(h_j)
as Z_p-modules, and b_(mp^j)(k)=h_j b_m(k).
Proof: the integral tensor algebra Z_p[zeta_m] tensor Z_p[zeta_(p^j)] is Z_p[zeta_(mp^j)]: the roots of both coprime orders are powers of a primitive root of order mp^j, conversely the product is primitive, and both free modules have rank phi(m)phi(p^j). Write z=zeta_m, xi=zeta_(p^j). Every monomial X^r with p^j not dividing r has coefficient L/r of valuation E-v_p(r)>=E-j+1=t_j. All remaining monomials evaluate identically at z xi and z. Thus A(z xi)=A(z) modulo p^t_j in the tensor algebra. For k<=t_j the quotient by (p^k,A(z xi)) is the quotient by (p^k,A(z)), which as Z_p-module is the direct sum of h_j copies of C_m/p^k C_m since the wild ring is free of rank h_j. The layer equality follows by comparing the successive truncated lengths. This is valid without any assumption of shallow roots or distinct reduction, for m=1 as well.

## Theorem 2 (deep odd-entry budget)
For j>=1, h_j is even, so
    v_p(R_(mp^j)) mod 2 = (sum_{k>t_j} b_(mp^j)(k)) mod 2.
If v_p(R_(mp^j)) is odd, then f_m is odd, b_m(t_j)>=f_m, and
    v_p(R_(mp^j)) >= f_m(h_j t_j+1).
Indeed every Smith layer is a multiple of f_m, using the decomposition into local cyclotomic DVRs of residue degree f_m (as in #373). Odd total implies f_m odd and a nonzero tail layer, hence b_d(t_j+1)>=f_m by monotonicity. The prefix theorem gives b_m(t_j)>0, hence at least f_m; all earlier b_m(k) are at least f_m. Sum the prefix and the first tail layer. Equivalently an odd wild column needs a tame local value A(z) divisible by p^t_j, and not just a singular residue. If C_m/p^t_j C_m has all elementary divisors of exponent <t_j, the entire wild column has even valuation, by monotonicity. The per-column t_j is stronger than applying the common depth E-a+1 to all wild conductors.

## Theorem 3 (prefix-subtracted common-zero index)
For two distinct wild conductors d=m p^j, c=l p^i, j,i>=1, put u=min(t_j,t_i). Define Z_dc=|C_d^Z tensor_Z C_c^Z| for the finite integral quotient modules C_d^Z=Z[zeta_d]/(A(zeta_d)) (not their p-localizations). #373 proves
    v_p(Z_dc)=sum_{k>=1} b_d(k)b_c(k).
Subtract the exact forced prefix
    W_dc(p)=h_j h_i sum_{k=1}^u b_m(k)b_l(k).
Then v_p(Z_dc)-W_dc(p)=sum_{k>u} b_d(k)b_c(k)>=0.
If both actual valuations are odd, the residual is >=f_m f_l. In fact if t_j<t_i, then at u+1 the c-profile is still in its known prefix and b_c(u+1)>=h_i f_l, so the residual is >=h_i f_m f_l; similarly if t_i<t_j it is >=h_j f_m f_l. This uses only Theorem 2 and monotonicity. Thus two odd wild columns require a deep collision, not merely the enormous automatic ramified prefix. The bound also transfers to the synchronized index T_dc since Z_dc divides T_dc integrally (#365/#373). For one tame and one wild conductor, the same prefix formula holds with the tame profile unchanged, but no positive tail bound follows from oddness of the tame valuation alone.

For global square cancellation M_n 1=0, all ramified odd-column sets must be even. Apply the odd-entry budget at each active wild vertex and the residual edge condition to each wild/wild matching edge. A complementary block with odd row parity must have at least one matching edge crossing its cut. These statements allow arbitrary divisor lattices/exponents and do not omit ramified rows. They sharpen only the wild/wild edges; tame/wild edges and all-even rows can still occur. The global proof obligation remains to force an odd row (or a cut/character contradiction), not to assume that every active row must contain a wild/wild edge.

## Verification and limits
Actual modular Smith controls (normalized actual A, not auxiliary polynomial): n=21,p=3,d=3 has exponents (2,3), t=2, v=5, attaining the bound 1*(2*2+1). For hard composite squares n=13225=115² at p=5, d=5,25 have all elementary exponents 1 of multiplicities 4,20, so the exact tensor length 80 consists entirely of forced prefix. At n=13689=117²,p=3,d=3,9,27,81 all exponents are 1 with multiplicities 2,6,18,54; the (3,9),(9,27),(27,81) tensor lengths 12,108,972 are likewise pure prefix. No odd wild column in a hard square is claimed. These controls do not extend known finite coverage.

Lean 4.36.0 now compiles `Yamamura.Research.WildSmithPrefix`: kernel-checked wild-prefix parity and deep-tail budget arithmetic, exact hard composite-square dimensions, and replay dimensions. Integral tensor module structure, truncated quotient isomorphism, conductor-shell totient accounting, actual Smith/critical-product coefficients, tame cancellation, mixed edges, and all-even columns remain unformalized. Local verification: PASS checker (10 exact actual modular Smith prefix controls at n=21,13225,13689 and four tensor-length controls); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. No fixed Target/Result/graph/route/STATUS/workflow changes. First formal goal: compile arithmetic lemma, then integral tensor isomorphism and truncated quotient lengths. First mathematical gap: uniform contradiction including tame rows, mixed edges, and all-even columns. No complete proof.

Replay:
    python3 Yamamura/Research/check_wild_smith_prefix.py
    lake exe cache get
    lake env lean Yamamura/Research/WildSmithPrefix.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.WildSmithPrefix` now compiles under Lean 4.36 and is kernel-checked: even-prefix tail parity `(h·pre+tail)%2=tail%2` and the deep-tail budget inequality `f(h·t+1) ≤ h·pre+tail`. Registered as graph node `wild-smith-prefix-input`. The integral tensor and truncated quotient bridge `C_(mp^j)/p^k ≅ (C_m/p^k)^φ(p^j)` remains unformalized.
