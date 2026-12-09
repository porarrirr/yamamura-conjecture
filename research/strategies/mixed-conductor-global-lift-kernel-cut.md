# Global lifting-kernel cuts for the actual mixed conductor norms

Refs #1 (target, exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550236473), #102/#231/#235/#253/#254/#305/#315/#328/#340/#342/#395/#396/#397/#399/#402. Primary role: mathematical research. Credit #253/#254 for the support bound, #305/#315 for prime-square/prime-power lifting filters, #396 for the wild-shell parity formula, #397/#402 for squareclass compression. The distinct delta is a global complementary-cut test on the **canonical squarefree kernel** of an arbitrary actual mixed-conductor block, with simultaneous lifting-depth constraints at divisor primes, and an explicit existence conclusion for a witness outside a prescribed congruence subgroup (including above-degree witnesses). No priority claim on the underlying support bound or fixed-prime local formulas.

## 1. Statement: a global cut theorem (unconditional, any odd square)

Let n=s^2>1 be odd, L=lcm(1,...,n), A=L F_n and R_d=Res(Phi_d,A)>0 for d>1 dividing n. Let D be the set of such d. Put H=lcm of the odd parts of (ell-1) over primes ell|n. For a positive integer c|n, c>1, choose any nonempty upper block C contained in {d in D:c|d}; let B=D\C (possibly empty), P_B=prod R_d over B, P_C similarly. Write K_B=sf(P_B), the positive squarefree integer obtained by retaining primes with odd exponent (not the radical). Let c_p=c/p^v_p(c).

Define an explicit forbidden-prime set F(n,c):
- 2 is forbidden;
- an odd p with c_p>1 is forbidden if p^H != 1 mod rad(c_p), or if c_p/gcd(c_p,p^H-1)>s-1.
An additional safe exclusion for p<=n is ord_(c_p)(p)>m-1, where m=floor(n/p^e), e=floor(log_p n), c_p>1. Here all moduli in orders are prime to p.

**Theorem A.** For every p in F(n,c), v_p(P_C) is even; indeed every upper column has even valuation. Consequently
    sf_F(prod_(d in D) R_d) = sf_F(P_B).
Here sf_F means the product of the odd-valuation primes in F. This is an equality of projected global squareclasses of actual norms, not a density result. The forbidden set is determined by n,c, not by a computed upper resultant, and applies to primes greater than n as well as primes below n. Any nontrivial projected lower kernel gives an actual odd-valuation witness, irrespective of cancellation elsewhere.

**Theorem B (aggregate congruence test).** For any prime q|c, h=v_q(c), set k_q=max{k>=0:q^k<=s-1}, u_q=max(1,h-k_q), K_B^(q)=K_B/q^v_q(K_B). If the actual discriminant is square then
    (K_B^(q))^H = 1 mod q^u_q.
If this congruence fails, there exists an odd prime p != q with odd v_p(disc F_n), and p^H != 1 mod q^u_q. In particular if the exact local squareclass tests of #396 have ruled out every p<=n as a witness, this implication supplies a witness p>n. More generally, if v=v_q((K_B^(q))^H-1)<u_q, there is such a p with v_q(p^H-1)<=v. When K_B^(q)=1 the test is silent.

For the largest prime q|n, q does not divide H. Thus for u_q>=2 the allowed units form a subgroup of order gcd(H,q-1), strictly smaller than the quadratic-residue subgroup of (Z/q^u_q)^*. This constrains actual odd support even when the ordinary quadratic test at q is silent. It includes prime-power degrees but does not require n to be a prime power, q to be largest, or p<=n. For general q with q|H the displayed congruence is still valid.

## 2. Proof

The normalized p-integral polynomial p^e F_n differs from A by a p-adic unit, so root incidences and normalized valuation parities agree. For odd p, put t=d/p^v_p(d). If t>1, every prime ideal over p of Q(zeta_d) has residue degree f=ord_t(p); hence f divides v_p(R_d), even at ramified primes. If the valuation is odd, f is odd and positive. Set B0=ord_rad(t)(p), J=t/gcd(t,p^B0-1). Odd-prime LTE gives f=B0 J, and B0 divides H because B0 is odd and divides the lcm of the (ell-1) for ell|t.

We recall and rederive the exact arithmetic bound from #253. If p<=n, the reduction of p^e F_n is H_m(X)^(p^e), H_m(X)=sum_(i=1)^m X^i/i. A nonzero primitive t-root of this reduction has minimal polynomial of degree f, so f<=m-1. In particular J+1<=m<p<=p^e, and J(J+1)B0<=n. The same reasoning holds when p|d, since the roots of Phi_d modulo p have order t (with multiplicity).

For p>n, t=d. Write M=n/J. The Frobenius orbit of a primitive d-root z over F_p(z^J) has J distinct elements, all roots of X^J-y with y=z^J. They are zeros of F_n if p|R_d. The order of y is d/J>1 and its degree is B0. Group the harmonic polynomial into residue classes mod J:
    B_r(Y)=sum_(i=0)^(M-1) Y^i/(Ji+r)  (1<=r<J),
    B_J(Y)=Y^(-1)+sum_(i=0)^(M-1) Y^i/(Ji+J).
Vanishing on the coset implies B_r(y)=0 for all r. Put D0=JY d/dY, S=1+Y+...+Y^(M-1), w_r=(-1)^(r-1) binom(J-1,r-1) and T=Y sum_r w_r B_r. Then (D0+r)B_r=S and T has degree M and nonzero top coefficient (finite-difference identity for the reciprocals). Iterating gives
    D0^k B_r=(-r)^k B_r+sum_(i=0)^(k-1)(-r)^i D0^(k-1-i) S.
At y, S(y)=0. Since sum w_r(-r)^i=0 for i<J-1, all Euler derivatives of sum w_r B_r through order J vanish at y. As p>n, ordinary derivatives through order J detect multiplicity, so T has at least J+1 as multiplicity at all B0 conjugates. Thus J(J+1)B0<=n. This proves the needed support bound without assuming splitting or a bound on singular depth.

Since n=s^2, J(J+1)B0<=n implies J<=s-1. Because c_p|t and B0|H, rad(c_p)|p^H-1 and c_p/gcd(c_p,p^H-1) divides J. For p<=n we additionally have ord_(c_p)(p)|f<=m-1. Hence any odd upper valuation satisfies all the eligibility tests. At 2 all R_d are odd: reduction of L F_n is a monomial of exponent the largest power of 2 <=n, and every odd-order root is a unit. This proves Theorem A. Its proof covers p|n and c_p=1 is intentionally left unrestricted.

For q|c and p!=q of odd upper valuation, the preceding divisibility forces v_q(p^H-1)>=max(1,h-k_q)=u_q. This remains true even when p divides some other prime-power part of d. Thus every prime dividing the q-free squarefree kernel of P_C is in the subgroup of units modulo q^u_q annihilated by H. Products stay in that subgroup. If the full product is square then K_B=sf(P_C); this follows by adding the actual valuations, and proves the necessary congruence. If the congruence fails, not every prime in K_B^(q) can be in the subgroup; at any offending prime the upper valuation is even, the lower valuation is odd, and the total valuation is odd. The more precise depth conclusion follows by applying the same product argument modulo q^(v+1). For square n the exact discriminant is n L^(1-n) times the product of R_d, and the prefactor is a rational square. QED.

Notice that Dirichlet or Chebotarev is not needed for this implication: the prime comes from the factorization of the fixed actual low norm. Conversely, mere existence of primes in a forbidden residue class says nothing about their divisibility of that norm.

## 3. Connection to #396/#397/#402 and the remaining obligation

For the cutoff C={d:q^h|d}, its q-valuation is entirely wild. In the notation of #396 the parity of that coordinate is
    sum_(tame O including identity) f_O lambda(O) * #{j>=h, j<=a : c_O>T_j(O)} mod 2,
where a=v_q(n). Its normalized q-unit is square. This supplies the omitted q-coordinate of the upper kernel when the #396 paper formula is used; Theorems A/B do not depend on that formula. The remaining coordinates, including ramification at other primes, satisfy the unconditional lifting filters above.

By #397, for every cut the compressed integer E_B has the same squareclass as P_B; the odd-layer pairing integer of #402 has this property as well. Thus K_B in the theorem can equally be sf(E_B), or the squarefree part of #402's paired integer for B. The congruence must be applied to the **canonical squarefree kernel**: applying it directly to E_B or to a product differing by a square is invalid because odd-order characters are not squareclass characters. This is a stronger restriction than a quadratic character condition on the block itself, but it is not a factorization-free algorithm for K_B.

The simultaneous defect test on c is stronger than checking each divisor-prime bound separately. For example when s is squarefree, c=n, and p is of odd order at every prime dividing s with v_ell(p^H-1)=1 at all ell|s, the product defect is s, which is impossible, even if each separate defect is <=s-1 (when s is composite). This statement uses the actual support bound; it is not an assertion that such a prime divides any actual factor.

What remains is to prove, for every hard degree not covered otherwise, a nontrivial forbidden projection for some cut (or another exact witness). In particular K_B can lie in all allowed subgroups, or be 1, and the large split primes can satisfy every congruence. No uniform exclusion of these configurations, square-gap bound, or claim of universal pointwise prime selection is made. The result replaces unrestricted mixed-conductor cancellation by a degree-dependent global necessary condition, and admits a witness above n if violated after small-prime escape.

## 4. Exact hard mixed-degree control

Take s=85683=3*13^4, n=7341576489, k=32 (6*2^32<=4n<7*2^32), q=13, c=q^6, C all conductors divisible by c. B consists of d>1 dividing N0=9*13^5=3341637. Then H=3, k_q=4, u_q=2. At p=157, p^H=1 mod 13 but p^H=131 mod 169. The defect q^5=371293 exceeds s-1=85682. So all high columns are even by Theorem A, despite the positive ordinary quadratic symbol of p at q.

For the lower block only, p^e=157^4=607573201 and m=12. Over F_157, gcd(H_12/X, X^N0-1)=X+57. Its single root 100 has exact order 39. Its Teichmueller lift modulo 157^2 is 3868 (100^157 mod 157^2), and the actual normalized evaluation 157^4 F_n(3868)=6908=44*157 mod 157^2. Thus the actual lower norm product has valuation exactly one, forcing an actual discriminant odd valuation by the cut theorem without computing the upper norms. At q=13, H_9(1)=4, gcd(H_9,G_9)=1 and Res(G_9,H_9)=1 mod 13, so all upper/lower ramified evaluations are units, and the lower block is square in Q_13. The ordinary q-local quadratic obstruction is genuinely silent. This is a strict actual eligible-support control, beyond the root cutoff of #399 (61304), **not a priority claim on degree coverage against all other open PRs**. We do not claim that the aggregate squarefree-kernel congruence itself was evaluated for this degree: the per-prime forbidden projection is certified.

## 5. Verification and handoff

Local exact Python/SymPy checker: 302 small modular support cells, 4 actual positive incidences of odd residue degree; no ramified positive incidence in that small sweep. The hard control uses independent leading-polynomial gcd and direct coefficient-denominator stratification at precision p^2 (1897 nonzero candidate terms), checks the q-local residue separately, and uses no full huge integer resultant. Mathematical proof is independent of finite checks. Lean 4.36.0 now compiles `Yamamura.Research.MixedConductorLiftKernel`: kernel-checked elementary defect inequality, parity cut, finite product/exists-factor certificates, exact hard-degree dimensions, strict lift-defect dimensions, and replay dimensions. Actual cyclotomic support, q-adic kernel projection, Teichmüller lifts, resultant/valuation bridge, and concrete harmonic controls remain unformalized. Local verification: PASS exact Python/SymPy checker (302 small support cells, hard `n=7341576489` control, strict simultaneous `n=14161` witness); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. No formal promotion. No Target/Result/graph/STATUS/route/workflow/verifier edits. Draft per AGENTS.md.

First formal goal: compile the elementary group-product and cut arithmetic candidate; then formalize the finite-field support bound, actual norm valuation and squarefree kernel bridge. First mathematical gap: prove a nontrivial forbidden projection (or another witness) for every residual hard square, including kernels contained entirely in the eligible subgroups and D=1.

Replay:
    python3 Yamamura/Research/check_mixed_conductor_lift_kernel.py
    lake exe cache get
    lake env lean Yamamura/Research/MixedConductorLiftKernel.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py


## 6. Concurrent review and strict simultaneous-defect control above the degree

Concurrent review through #420 identified #413/#414/#417, which independently establish the global q-adic cut/kernel mechanism, with sharper individual conductor/order-dependent depth bounds and a direct large-prime tail criterion. Credit these PRs explicitly. Theorem B as originally stated is a simpler, generally weaker consequence of their individual lifting restrictions; it is not a stronger result or a priority claim over those PRs. The actual delta retained here is the **simultaneous defect projection** of Theorem A, which can rule out a prime that passes every individual congruence of #413/#414, and the following actual independent above-degree control. This uses the already known #253 capacity; it is not a new proof of that capacity.

Take the hard mixed square n=119^2=14161=7^2*17^2, c=n, C={n}, B all proper nonidentity divisors. Here H=3, p=44269>n is prime, p=1 mod 7 and mod 17, p^3=15 mod 49 and 154 mod 289. Thus p satisfies the individual upper-kernel congruences of #413/#414 (their individual depth levels are both 1), but the simultaneous defect is exactly 119>s-1=118. Hence p has even valuation in the primitive norm R_n; in fact the original #253 inequality excludes all support since B0=1, J=119. The genuine full **proper-conductor** gcd census, independently grouping every one of the n harmonic terms modulo each d, is

    d:       7  17  49  119       289  833  2023
    deg gcd: 0   0   0    1         0    0     0

The sole gcd is X-10078 at d=119; its root has exact order 119. Its Teichmueller lift mod p^2 is 1540349933 and the direct complete normalized evaluation F_n(lift)=1802323797=40713*p mod p^2. Therefore the actual lower block has odd valuation, and Theorem A yields v_p(disc F_n) odd at p>n. This is a strict actual witness of the difference between individual subgroup tests and the joint defect test, not new overall degree coverage (#250 already covers s=119). The witness came from a bounded exploratory search; its proof uses only the displayed exact certificate and the general theorem. The full simultaneous test does not require an actual upper resultant or any assumed distribution of primes.

A standalone independent replay of this control passed (seven full proper-conductor gcds and the full n-term p^2 evaluation). The initial scan found the example at its 27th eligible prime, after checking primes below 1,500,000 until the first hit; no universal coverage follows. The committed checker now includes this control. The universal nontriviality of the projected low kernels remains open. Consolidate with #413/#414/#417 rather than duplicating their stronger individual q-adic restrictions.

## Lean verification status

`Yamamura.Research.MixedConductorLiftKernel` now compiles under Lean 4.36 and is kernel-checked: defect-root bound `J(J+1)B≤s² ⇒ J<s`, cut parity, kernel product closure `(∏ fᵢ)^k = 1` and its witness contrapositive `exists_factor_pow_ne_one` (the defect projection input), strict lift-defect dimensions. Registered as graph node `mixed-conductor-lift-kernel-input`. Actual cyclotomic support, valuation bridges, and forbidden kernel projection remain unformalized.
