# Global q-adic lifting-depth cuts for actual high-conductor blocks

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550165494), #253/#254/#301/#305, #373/#391/#396/#397. Primary role: mathematical research. Base 00c744462ecc6345bdaab4d24841d3acf07b9029. Concurrent PR metadata checked through #401; #399 already covers the hard numerical control below. Credit #253 for the coset multiplicity capacity, #305 for the prime-square Teichmuller kernel condition, #396 for local squareclass computation, #397 for the Smith energy. The delta is a conductor-dependent lifting-depth cut valid for arbitrary odd squares, including mixed and ramified conductor support, and a global large-prime squarefree-kernel criterion. No universal selector or new solved degree frontier is asserted.

## 1. Global support theorem

Let n=s^2>1, s odd, L=lcm(1,...,n), A=L F_n and R_d=Res(Phi_d,A)>0 for d>1 dividing n. Then disc(F_n)=n L^(1-n) product_d R_d, with square prefactor. Each R_d is odd since A mod 2 is a monomial with unit coefficient and Phi_d(0)=1.

For each prime q|n define u_q as the odd part of q-1 and t_q=max({v_q(r-1): r prime, r|n, r!=q} union {0}). For an integer b>=1 let
    C_q(n,b)=max{l+t: l>=0, 0<=t<=t_q, q^l(q^l+1)b q^t <= n}.
For an empty set the support condition below is impossible. Write C_q=C_q(n,1).

**Theorem.** For every d|n with j=v_q(d)>0 and every prime p!=q dividing R_d, put b=ord_q(p). The cutoff set is nonempty, and
    v_q(p^(q-1)-1) >= max(1,j-C_q(n,b)).
If v_p(R_d) is odd, then b|u_q and
    v_q(p^u_q-1) >= max(1,j-C_q(n,b)).
The statement includes p|n, and imposes no upper bound on p.

Proof. p is odd by the mod-2 argument. Let d0=d/p^v_p(d)>1; q^j still divides d0. Put B=ord_rad(d0)(p), J=d0/gcd(d0,p^B-1). By odd-prime LTE, ord_d0(p)=BJ. A prime of Q(zeta_d) above p has residue degree f=ord_d0(p), also in the ramified case; hence f divides v_p(R_d). In particular odd valuation implies B and b are odd.

The support bound J(J+1)B<=n is #253 (see its exact coset proof for p>n, where necessarily p does not divide d). For p<=n, independently, the reduction of A is a nonzero scalar times H_m(X)^(p^e) with e=floor(log_p n), m=floor(n/p^e)<p, H_m=sum_{k=1}^m X^k/k. The roots of Phi_d reduce to primitive d0-th roots even when p|d. If p divides R_d, a root of H_m has degree f=BJ<=m. Thus J+1<=m+1<=p<=p^e and J(J+1)B<=mp^e<=n. This uses only divisibility, not valuation depth.

Let t=v_q(B), l=v_q(J). Since B is an lcm of orders modulo primes dividing d0, t<=t_q; b divides B and is coprime to q. Consequently B>=b q^t, J>=q^l, and q^l(q^l+1)b q^t<=n. LTE gives
    v_q(p^B-1)=v_q(p^b-1)+t,
    l=max(0,j-v_q(p^b-1)-t).
Hence j<=v_q(p^b-1)+t+l and t+l<=C_q(n,b). The valuation v_q(p^b-1) is at least 1 and equals v_q(p^(q-1)-1), since (q-1)/b is prime to q. If f is odd, b|u_q and the same equality holds with u_q instead. QED.

This also provides a stricter individual exclusion using b rather than 1. If desired t_q may be computed using rad(d0) rather than rad(n); the uniform form is convenient for blocks.

Since J(J+1)B<=s^2 implies J<s, a simpler (weaker) cutoff is floor(log_q(s-1))+t_q. The exact C_q accounts for the simultaneous cost of q^t in B and q^l in J. For q the largest prime factor, t_q=0 and C_q=floor(log_q(s-1)). Indeed q^l(q^l+1)<=s^2 iff q^l<=s-1.

## 2. A global squareclass cut and p>n escape

Fix k>=1. Let H be any nonempty subcollection of conductors d with v_q(d)>=C_q+k; let L0 be the complementary conductors (possibly empty). Define P_B=product_{d in B}R_d and for X>0 let sf_{>X}(P) be the product of primes p>X with odd valuation in P. Likewise let sf^{(q)} denote the ordinary squarefree kernel with q removed.

For all primes p!=q dividing P_H to odd order,
    p^u_q = 1 mod q^k.
This follows because at least one factor has odd valuation. Thus sf^{(q)}(P_H)^u_q=1 mod q^k, and sf_{>n}(P_H)^u_q=1 mod q^k. The same holds for the exact squareclass representative E_H of #397 (define E_empty=1). For all prime divisors p!=q of P_H (not merely odd valuations), the analogous condition with exponent q-1 holds.

**Corollary (global necessary condition).** If the actual discriminant is square over Q, then sf^{(q)}(P_L0)^u_q=1 mod q^k and sf_{>n}(P_L0)^u_q=1 mod q^k. The same statements hold replacing P_L0 by E_L0.

**Corollary (large-prime witness).** If sf_{>n}(E_L0)^u_q != 1 mod q^k, there exists a prime p>n for which the actual discriminant has odd valuation. Proof: the product in the hypothesis cannot consist entirely of elements of the subgroup {x in (Z/q^k)^*: x^u_q=1}. Choose an odd-support prime outside that subgroup. Its upper-block valuation is even by the theorem, whereas its complementary-block valuation is odd by construction. Thus the full valuation is odd. This conclusion does not rely on any test at p<=n.

If every p<=n is locally square (including the unit/valuation conditions in #396 for odd p and the separate 2-adic result), then every p<=n outside the subgroup and different from q has even valuation in P_L0. Consequently failure of sf^{(q)}(E_L0)^u_q=1 mod q^k also produces a prime p>n witness in that situation. This is a cross-scale global constraint, not a new local formula. Under full squareness, all such cuts for all q and k must hold simultaneously. It does not suffice to show the raw norm has a nontrivial residue: one needs the canonical odd-valuation kernel. No factorization-free method for extracting that kernel or proof of its required nonmembership is supplied.

For n=q^(2b), q prime, C_q=b-1. The cut consisting of d=q^j, j>=b+k-1, therefore has odd-support primes p satisfying p^u_q=1 mod q^k for every 1<=k<=b+1. The factor at q is a unit at all conductors since q^2b is the highest denominator power and the normalized polynomial reduces to a monomial. For b=1,k=2 this recovers the upper-kernel condition of #305; b>1 gives new multi-conductor and deeper cut instances. Mixed conductors also enter without requiring n to be a prime power: for example if q is the largest prime and s=q^b u with 1<u<q, then C_q=b, and the top q-adic layers j>=b+k satisfy the same conclusion.

## 3. Exact independent controls

Standard-library Python replay directly computes actual p^e F_n values modulo p^2 at lifted roots and checks complementary conductor gcds or excludes them by residue-field degree. Two exact controls:
* n=81, q=3, p=1039>n: unique singular primitive cubic root x=898, lift 1029508, value 569372=1039*548 mod 1039^2. All other conductors are units by direct polynomial gcds. p^(q-1)=7 mod 9, outside the high-cut subgroup. This is a large-prime example, not a third-quarter degree.
* n=101^4=104060401 (s=10201), p=607, e=2,m=282: unique singular primitive 101st root x=370, lift 300228, value 168746=607*278 mod 607^2. Phi_(101^2) is coprime to H_m by exact Euclidean division; higher conductors have residue degree greater than m. p^100=9596 mod 10201. Hard quarter k=26. This is already in concurrent #399's verified range, so no new frontier or priority claim.

Mixed-degree replay n=81,225,441,729 at ten primes: 111 actual modular root checks, 3 positive support incidences, all cutoff congruences pass. The script also checks ramified reductions by stripping p from d. An exploratory p>6561 split cubic search through 3,000,000 found no eligible singular primitive cubic root with p=1 mod 3 but p!=1 mod 9; this is not a statement about other conductors or local witnesses and is not used in the proof.

Lean 4.36.0 now compiles `Yamamura.Research.GlobalQadicHighConductorCut`: kernel-checked cutoff-depth and square-degree-defect arithmetic plus exact hard fourth-power dimensions and replay dimensions. Residue orders, LTE lifting depths, cyclotomic coset capacity, q-adic norm congruences, and actual kernel bridge remain unformalized. Local verification: PASS exact Python checker (full row controls at `n=81` and hard `n=101^4`, 111 mixed-degree modular root comparisons with 3 positive incidences); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First remaining formal goal: formalize order/LTE and the #253 capacity implication. First mathematical gap: force nonmembership of at least one actual complementary kernel, or some local witness, for every prescribed residual hard degree. The all-even case, simultaneous subgroup membership, and many degrees for which high cuts are empty remain open. This is a partial global criterion, not proof of the conjecture. No Target/Result/graph/STATUS/route/workflow/verifier change.

Replay:
    python3 Yamamura/Research/check_global_qadic_high_cut.py
    lake exe cache get
    lake env lean Yamamura/Research/GlobalQadicHighConductorCut.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.GlobalQadicHighConductorCut` now compiles under Lean 4.36 and is kernel-checked: cutoff depth arithmetic `j−C≤v`, square degree defect `J(J+1)B≤s² ⇒ J<s`, hard control and replay dimensions. Registered as graph node `global-qadic-high-cut-input`. Cyclotomic support, LTE, #253 capacity bridges remain unformalized.
