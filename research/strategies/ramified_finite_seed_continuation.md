# Finite ramified-seed continuation (candidate; independent checks of #40)

Refs #1 (target, exploration), #14, #40, #42. Primary role: mathematical research. The initial valuation-one investigation overlaps with #40, which appeared during this task; its proof and calculations below are independent verification of a specialization, not a claim of priority. The finite-seed continuation lemma is a separate reduction. Harmonic differentiation and geometric-series identities are Lean verified; coefficient recursion and valuation transfer are not.

## 1. Arbitrary finite-seed continuation

Let p be an odd prime, m an odd positive integer prime to p, h=floor(log_p m), n_e=mp^e, q_e=p^(h+e), and A_e=q_e F_(n_e). For e>=1 set R_e=Res(G_(n_e),A_e), G_n=1+X+...+X^(n-1). Suppose at one index E>=1 that for every n_E-th root z (including 1), v_p(A_E(z))<h+E. Valuations on algebraic extensions are normalized by v_p(p)=1. Then all these evaluations are nonzero, and for every e>=E:

* the maximum root-evaluation valuation is the same as at E, and t=v_p(A_e(1))=v_p(A_E(1));
* R_(e+1)/(R_e^p A_e(1)^(p-1)) is in 1+p Z_p;
* if V_e=v_p(R_e), then V_e=(V_E+t)p^(e-E)-t, and the normalized unit residue of R_e modulo p is constant;
* [R_e]=[R_E] in Q_p^*/Q_p^*2. Along each fixed parity of e, the discriminant square class is constant (for n_e odd use D_e=(-1)^((n_e-1)/2) n_e q_e^(-(n_e-1))R_e).

Proof: exact coefficient identity (the prerequisite harmonic derivative `H_n'=G_n` and geometric factorization are kernel-checked in `Yamamura.Research.SingularCyclotomicTaylor`)
A_(e+1)(X) - A_e(X^p) = p^(h+e)(p-1) + p^(h+e+1) sum_(1<=k<=mp^(e+1),p∤k) X^k/k.
At a root z of unity the difference has valuation exactly h+e. The p-th power map from mu_(n_(e+1)) to mu_(n_e) is surjective with p-element fibers. Hence each evaluation differs from A_e(z^p) by a strictly higher valuation term, so the maximum and t persist inductively. The quotient of the two evaluations belongs to 1+the maximal ideal in a common splitting field. Multiply over z≠1; each nonidentity fiber contributes p factors, and the identity fiber contributes p-1. The quotient is rational and has reduction 1 in the residue field, hence belongs to 1+p Z_p. This gives the valuation recurrence and unit congruence (the unit to the p-th power is unchanged modulo p and every unit to the (p-1)-st power is 1). Odd p implies all factors in 1+p Z_p are squares by Hensel. The sign and n_e factor in D_e preserve square class along every second step, since q_e^(n_e-1) is a square. QED (candidate).

A finite sufficient certificate for the seed is an identity U A_E + V(X^(n_E)-1)=p^K over Z_p[X] with K<h+E (e.g. Smith denominator of inverse multiplication). Evaluate at each root to get v_p(A_E(z))<=K. This avoids splitting fields in a successful certificate; it is sufficient, not necessary. No theorem guaranteeing a successful seed for every m,p is claimed.

## 2. Independent first-singular base check of #40

Take m<p, e>=2 and H_m=sum_(i=1)^m X^i/i. In the valuation ring of any splitting field,
A_e(z)=H_m(z^(p^e))+p B(z^(p^(e-1)))+O(p^2),
where B(Y)=sum_(1<=k<=mp,p∤k) Y^k/k.
For beta the residue of z^(p^(e-1)), beta^m=1. Modulo the maximal ideal B(beta)=(sum_(a=0)^(m-1) beta^(ap))(sum_(r=1)^(p-1) beta^r/r). If beta!=1 the first factor vanishes since p is prime to m. If beta=1 the second vanishes by pairing r,p-r. Thus v_p(A_e(z)-H_m(z^(p^e)))>1. If all evaluations of H_m on mu_m have valuation <=1, the normalized resultant has the same square class as W=Res(G_m,L_m H_m), where L_m=lcm(1,...,m) is a p-unit. Exact valuation is p^e v_p(W)+(p^e-1)v_p(H_m(1)). The discarded powers of L_m have even exponent.

Integer criterion: set T=Res(X^m-1,L_m H_m), r=deg gcd(X^m-1,L_m H_m mod p). All m-th roots lie in an unramified extension and are distinct mod p. Therefore v_p(T)=r is equivalent to all root valuations <=1 (the number of positive valuations is exactly r). It includes v_p(W)>1 provided multiple distinct singular roots each have valuation 1. This is a simple checkable specialization of #40. In particular when m is a square, e is positive even and v_p(W) is odd, D_e is nonsquare.

Certified finite base pairs (m,p) with v_p(T)=r and odd v_p(W): (9,37),(9,229),(9,367),(25,401),(25,5741),(49,491). Thus for each pair all degrees mp^(2k), k>=1, pass by a valuation witness, including the singular branch excluded by a nonzero-resultant mod p test. E.g. n=12321 has v_37(R_2)=1369 and v_37(D_2)=2-2*12320+1369=-23269. These are examples of the general #40 result, not a new general theorem relative to it.

The exponent-one constant term is essential: m=11,p=683 has v_p(T)=r=1 and normalized W residue 119, while direct split CRT of A_1 gives (valuation,unit)=(683,11). Their quadratic characters differ. This refutes extending the uncorrected H_m transfer to e=1; it does NOT refute #40, which includes the constant correction. Higher valuation exclusions: (7,11),(29,43) both have v_p(T)=2,r=1.

## 3. A seed beyond the valuation-one hypothesis

For (m,p)=(7,11) and (29,43), exact modular arithmetic gives at E=3 respectively A_3(1)=1210 mod 11^3 and 62866 mod 43^3, both valuation 2; the only positive-valuation root of H_m mod p on mu_m is 1 (T has valuation 2, W valuation 0). Thus A_3(z) is a unit when z has nonidentity prime-to-p component.

At a primitive p^j-th root z (1<=j<=3) write pi=z-1. The derivative gives the exact identity
A_3(z)-A_3(1)=p^3 sum_(l=1)^n binom(n,l) pi^l/l.
For b=v_p(l), the term valuation is at least 6-2b+p^b/phi(p^j), with equality at l=p^j by Lucas applied to binom(n-1,p^j-1). The bound strictly decreases up to b=j and increases afterwards (successive difference -2+p^(b-j+1)); for a fixed b=j the unique smallest l is p^j. Consequently the difference has valuation 6-2j+p/(p-1). For j<3 it exceeds 2; for j=3 it is 1+1/(p-1)<2. Hence the maximum of v_p(A_3(z)) is 2<3. The seed criterion applies although the base criterion of #40 does not. It gives V_3=p^3+2(p^2-1), t=2, so for every e>=3,
V_e=p^e+2p^(e-1)-2.
The normalized resultant unit residue is constant in e (no numerical value asserted here). This recovers the parity behavior in #42 and adds exact recurrence and stability of the unit for any successful seed, not just harmonic-identity singularities. For m=29,p=43, even e>=4 give odd discriminant valuation, already independently covered by #42.

## 4. Independent replay and remaining goals

python3 Yamamura/Research/singular_tower_transfer.py
Python 3.13.5, SymPy 1.14.0, NumPy 2.3.5. 12 exact integer resultant/gcd certificates, two higher-valuation controls, nine coefficient projections, four full multiplication determinants (mod p², unit-pivot elimination then divide remaining block by p), five split CRT block determinants, and exponent-one controls including the counterexample above passed. For the 9*37^2 example, split CRT gives (1369,11); its Legendre class agrees with W. Full matrix tests for n=507,605 independently gave (169,4),(121,2). Initial replay 4.20s, peak RSS 141504 KiB. The seed A_3(1) residues are computed by the additional normalized coefficient loop. None is a universal computational coverage claim.

Lean/lake/elan not installed; git ls-remote failed DNS (Could not resolve host: github.com). Cache, unit tests and verify.py NOT RUN. The harmonic coefficient calculus prerequisite is now formalized. First remaining formal goal: prove the coefficient identity for A_(e+1)-A_e.comp(X^p), then root-fiber multiplicity and strict valuation transfer in a finite splitting field. On a Lean-enabled checkout: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Keep all results at candidate status. Next mathematical obstacle: construct finite seed certificates when the base evaluations have deeper or simultaneous nonidentity singularities; even perfect continuation does not provide a p-adic witness for arbitrary odd squares (notably prime squares). Need a degree-dependent prime or different global argument.
