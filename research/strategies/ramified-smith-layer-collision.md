# Ramified Smith layers of the actual common-zero collision index

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549126016), #315/#323/#338/#340/#341/#342/#348/#357/#365/#367. Primary role: mathematical research. Main base 00c744462ecc6345bdaab4d24841d3acf07b9029. Latest PR list through #372. Candidate prose proof; not a universal proof.

## 1. Exact local Smith profile (including ramification)

For odd n>1 use the fixed A=L F_n, L=lcm(1,...,n). Let d>1 divide n, O_d=Z[zeta_d] and a_d=A(zeta_d). The actual norm R_d is a positive odd integer (conjugate pairs and the mod-2 monomial). Set C_d=O_d/(a_d), a finite additive group of order R_d. For a prime p write d=p^r d', p coprime to d', e_d=phi(p^r) (including phi(1)=1), f_d=ord_{d'}(p) (order modulo 1 is 1). At every prime P over p let k_P=v_P(a_d) for the integer ideal valuation, so v_P(p)=e_d. Write k_P=e_d h_P+t_P, 0<=t_P<e_d.

The p-primary Z_p-module of C_d is the direct sum over P of
    (Z_p/p^(h_P))^((e_d-t_P) f_d) plus
    (Z_p/p^(h_P+1))^(t_P f_d).
Zero exponent summands are zero modules.

Proof: completion decomposes into local DVRs with residue field size p^f_d. For O_P/(pi^k), the length over Z_p of p^(j-1) C / p^j C is
    f_d min(e_d, max(0,k-e_d(j-1))).
Indeed the quotient is pi^min(k,e_d(j-1)) O_P / pi^min(k,e_d j) O_P, with successive residue quotients of cardinality p^f_d. These lengths determine all elementary divisors by differences. Thus if b_d(j)=dim_Fp(p^(j-1) C_d / p^j C_d) (computed on the p-primary part), then
    b_d(j)=f_d sum_P min(e_d,max(0,k_P-e_d(j-1))),
    v_p(R_d)=sum_{j>=1} b_d(j)=f_d sum_P k_P.
In particular, when p|d and p is odd, e_d is even; all full layers from an individual P contribute even integers. The odd norm parity is exactly the parity of sum_P f_d t_P, NOT the parity of the first layer.

## 2. Exact common-zero index

For d!=c use the integral finite free algebra of #365:
    C=Z[X,Y]/(Phi_d(X),Phi_c(Y)),
    a=A(X), b=A(Y), Z_dc=[C:(a,b)].
The quotient is canonically C_d tensor_Z C_c, since tensoring the two quotient presentations imposes exactly (a,b). Over Z_p, tensoring cyclic modules of lengths u,v gives a cyclic module of length min(u,v). Expanding min(u,v)=sum_{j>=1} 1_{j<=u} 1_{j<=v} gives the exact formula
    v_p(Z_dc)=sum_{j>=1} b_d(j)b_c(j).
Equivalently sum over prime ideals P,Q of the dot products of their local layer profiles above. This extends the unramified common-zero formula of #365 to arbitrary p, without incorrectly treating a ramified tensor algebra as an etale product. For e_d=e_c=1 it recovers the formula of #365. The normalized real and complex scalar contents of #367/#268 are different indices; no superiority claim over their exact support extraction. In particular no general ramified valuation formula for the larger synchronized equality index T_dc is asserted.

The containment (a-b,aa'-bb') subset (a,b) from #365 implies Z_dc|T_dc integrally even in ramified rows; a'=A(X^-1), b'=A(Y^-1). T_dc is finite by the strict monotonicity argument in #365. Hence the exact formula yields lower bounds for both Z and T at every prime. This is not an upper bound.

## 3. Stronger lower bound from the actual harmonic leading term

For p<=n, let E=floor(log_p n), m=floor(n/p^E)<p, H_m(X)=sum_{i=1}^m X^i/i over F_p. Direct reduction gives A(X)=(L/p^E) H_m(X)^(p^E) modulo p. Since d|n, r<=E and e_d<=p^E. The standard cyclotomic reduction Phi_d=Phi_{d'}^(e_d) mod p and separability of Phi_{d'} imply
    b_d(1)=deg gcd(Phi_d mod p,A mod p)
          =e_d deg gcd(Phi_{d'} mod p,H_m).
Indeed each common irreducible factor occurs in H_m^(p^E) with multiplicity at least p^E, saturating its multiplicity in Phi_d. This includes d'=1. The first equality follows directly from C_d/p C_d = F_p[X]/(Phi_d,A). The deg gcd on the right is a multiple of f_d. Consequently p|R_d implies b_d(1)>=e_d f_d, and at every p<=n,
    p|R_d and p|R_c => v_p(Z_dc)>=e_d e_c f_d f_c.
For p>n both conductors are unramified and the same bound with e_d=e_c=1 follows from the local profile formula. This strengthens the unramified-only weighted bound to ramified pairs. It uses the actual fixed harmonic coefficients, not a freely chosen polynomial. For ramified odd p, every nonzero local branch has k_P>=e_d by the same saturation (or from the mod-p quotient); an odd k_P therefore satisfies k_P>=e_d+1.

## 4. Whole-row and complementary-block constraints

Let D be the nontrivial divisors of n and M_{p,d}=v_p(R_d) mod 2. For each p define w_d=e_d f_d and J_p={d:M_{p,d}=1}. If P_n is a square, every J_p has even cardinality. Every perfect matching of J_p then consists of pairs satisfying
    v_p(T_dc)>=v_p(Z_dc)>=w_d w_c.
In particular for an arbitrary complementary partition S,T of D, put Z_ST=prod_{d in S,c in T} Z_dc, and K_S={p:v_p(prod_{d in S} R_d) odd}. Under full squareness the corresponding set for T equals K_S, and
    v_p(Z_ST)>= (sum_{d in J_p intersect S} w_d)
                 (sum_{c in J_p intersect T} w_c)
for all p (the bound in fact holds without squareness). For p in K_S both sums are positive under squareness. Thus the squarefree kernel of the actual S product divides Z_ST, with the displayed stronger weighted exponents. This covers arbitrary exponent patterns and p dividing n. To combine with a character of prime conductor q|n, recall #315's vanishing of odd rows for q|d when p!=q and (p/q)=-1; restrict the same bound to the corresponding eligible pairs. No independence of block signs is needed. However the existence of a nonempty K_S or an incompatible weighted cut is not established for every n. If all columns have even valuations then J_p is empty for every p and the inequalities are vacuous. The result does not exclude that case.

The main mathematical obligation remains a uniform obstruction to the actual all-one kernel (including the all-even case). A new sufficient condition would be a cut S with an odd block prime p whose eligible T columns cannot supply the necessary collision length. The index formulas alone give no such universal upper bound or guaranteed p. Neutral inflations #323/#338 and growing escape #342 remain obstacles; #348 supplies signs only on selected small-budget blocks.

## 5. Validation and handoff

Standalone Python 3/SymPy exact replay passed seven actual pair checks: Smith normal forms of multiplication by A in O_d,O_c, independent Hermite normal form of the concatenated tensor multiplication matrices, and modular gcd degree. At n=21,p=3,d=3 the elementary lengths are (2,3), showing a ramified odd norm despite even first layer. At n=63,p=3,d=3,9 the profiles are (2,2) and six copies of 2, giving v_3(Z)=24. At n=99,p=19,d=3,9 the common index has valuation 1. Square n=225 (fourth quarter) and hard n=441 supply additional small-conductor controls; no new solved degrees. These are bounded controls, not universal proof.

Lean 4.36.0 now compiles `Yamamura.Research.RamifiedSmithLayerCollision` with no `sorry`: kernel-checked weighted first-layer product bounds, even full-layer lengths, exact hard n=441 dimensions, and replay dimensions. Cyclic tensor length identities, local DVR Smith profiles, ramified harmonic gcd bounds, common-zero tensor indices, synchronized-index divisibility, weighted complementary cuts, and actual norm bridges remain unformalized. Local verification: PASS standalone Python checker (7 actual Smith/Hermite and modular gcd comparisons, including ramified n=21,63 and hard n=441); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. No Target/Result/graph/STATUS/verifier changes. First formal goal: compile the elementary lemma, then formalize the cyclic tensor length identity and local DVR Smith profiles. Replay:
    python3 Yamamura/Research/check_ramified_smith_layer_collision.py
    lake exe cache get
    lake env lean Yamamura/Research/RamifiedSmithLayerCollision.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.RamifiedSmithLayerCollision` now compiles under Lean 4.36 and is kernel-checked: the weighted first-layer tensor bound `w₁·w₂ ≤ z` from component bounds, and even ramification degree giving even full-layer length `e·f`. Registered as graph node `ramified-smith-layer-input`. Cyclic tensor length, local DVR profiles, the p-primary Smith layer identity `b_d(j)=f_d·Σ_P min(e_d,max(0,k_P−e_d(j−1)))`, and the synchronized index divisibility remain unformalized.
