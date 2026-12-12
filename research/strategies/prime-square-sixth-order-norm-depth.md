# Prime-square stripped ratio and deep-lift common-support mass

Refs #1 (target/exploration), scope comment https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7545003226; #235/#251/#253/#255/#256/#276/#283/#284/#301/#304/#305/#307/#308. Mathematical research, candidate status.

Concurrent review through #320: #311 independently proves a STRONGER depth-seven relative norm expansion, including the depth-six formula below. Credit #311; the derivation in section 1 is an independent check, not a novelty claim. #318 gives fourth-digit upper orbit-charge and height conditions, #315 gives a depth staircase for larger prime powers. The distinct delta here is the two-sided signed valuation-difference test after stripping all primes <=q² (with a weighted lift-depth and residue-degree constraint), and the quantitative mass obstruction for common high primes with bounded size and deep lifts. #310 supplies a spectral barrier to the usual Band-2 GRH approach. Neither a universal pointwise proof nor new finite degree coverage is claimed.

## 1. Independent depth-six replay

Let q>=7 be prime, n=q², L=lcm(1,...,n), u=L/q², A=L F_n, U=Res(Phi_q,A), V=Res(Phi_(q²),A). These are positive odd q-units and the discriminant has squareclass [UV]. Write H=sum_(i=1)^(q-1) 1/i in Z_(q). Then

    V/U^q = 1 - 2 q³ H mod q⁶.                              (1)

The congruence is in Z_(q); U is a unit there. In particular v_q(V/U^q-1)=5 if v_q(H)=2, independently of u. This is a special case of concurrent #311.

Proof: write C=q² F_n and K=Q(eta), E=Q(z) for primitive q and q² roots eta=z^q. Work q-adically in the cyclotomic integer rings, with rational coefficients localized at q. Let h(Y)=sum_(i=1)^(q-1) Y^i/i and B(Z)=1+sum_(1<=j<q²,q∤j) Z^j/j. Then C(z)=1+q h(eta)+q² B(z). The relative trace of any integral element of E is divisible by q in the localized base ring, by the monomial trace formula Tr_(E/K) z^j=q z^j when q|j and zero otherwise. In particular Tr_rel B=q, and B=1 mod q since grouping coefficients by residue r mod q gives the geometric sum of eta. Wolstenholme's congruence H=0 mod q² follows by pairing i,q-i and summing inverse squares mod q.

At eta, grouping the q nonmultiples in each residue class gives C(eta)=1+q²+qH+q³ h(eta)-q⁴(q-1)h_2(eta)/2 mod q⁵, where h_2(Y)=sum_i Y^i/i². Indeed sum_(a=0)^(q-1) 1/(qa+r)=q/r-q²(q-1)/(2r²) mod q³, since sum a² is divisible by q. The trace of h is -H and that of h_2 vanishes mod q. Expanding the q-adic logarithm gives

    log N_K C = (q-1)q² + (q-1)qH - (q-1)q⁴/2 mod q⁵.    (2)

For the upper norm use Tr_E log C, expanding to fourth order. All further terms vanish mod q⁶ after trace (q>=7 and the monomial trace is divisible by q). We have Tr_K h²=2H-H² by the trace of eta^j and the identity sum_(i+j=q)1/(ij)=2H/q. Also Tr_K h³=0 mod q²: it is -H³ plus q times the sum of 1/(ijk) over i+j+k=0 mod q, and this latter sum vanishes modulo q by the involution (i,j,k)->(q-i,q-j,q-k). Tr_K h⁴=0 mod q since all monomial traces are -1 mod q and H=0 mod q. Since B=1 mod q and Tr_rel sends q multiples to q² multiples, Tr_E B²=q(q-1) mod q² and Tr_E h²B=q Tr_K h²=0 mod q². Thus the full log expansion is

    log N_E C =
      -q² H + q³(q-1) - q³(2H-H²)/2
      + q⁴ H + q⁴ Tr_K h³/3 - q⁵(q-1)/2 mod q⁶
    = q³(q-1) - q² H - q³ H - q⁵(q-1)/2 mod q⁶.

Subtract q times (2): the difference is -2q³ H mod q⁶. Exponentiation preserves this congruence because q³H lies in q⁵. The factors u^(q(q-1)) cancel identically, proving (1). Logarithms here are only applied to 1+q times integral elements. The trace/log identity follows from the sum over embeddings and multiplicativity of the convergent q-adic logarithm.

## 2. Above-degree signed difference test (pointwise, unconditional)

For p!=q put B_p=ord_q(p), w_p=v_q(p^(q-1)-1)>=1. Let e_p=v_p(V)-v_p(U) be SIGNED. Define the rational q-unit

    Z=(V/U) prod_(p<=n, p!=q) p^(-e_p).

The strip removes the entire small-prime part; Z=prod_(p>n) p^e_p. The test does not need the large integer V: by (1),

    Z = U^(q-1)(1-2q³H) prod_(p<=n,p!=q) p^(-e_p) mod q⁶.    (3)

Here U itself is needed only modulo q⁶, and small-prime valuations must be exact. No approximation to their parity suffices. The formula is also available with any finite strip instead of p<=n.

**Theorem.** If D=v_q(Z^(q-1)-1)<6 and UV is a square, then there is p>n with

    e_p != 0,  e_p even,
    w_p + v_q(|e_p|) <= D,
    lcm(2,B_p) | e_p.

In particular the factor with larger p-valuation contains a repeated prime p>n; its valuation is at least lcm(2,B_p), so its contribution to log height is at least lcm(2,B_p) log p. If w_p=1, the prime cannot divide V at all (#253/#305), so this is a private repeated lower-factor prime. The stronger constraint includes p with w_p>=2 and detects an upper-factor repeated prime or an imbalance at a common prime. Unlike #307's lower-only stripping, this uses a signed two-factor quotient and does not require nonzero first Fermat quotient of u.

Proof: global squareness makes all e_p even. Both norm valuations are multiples of B_p by the unramified norm formula (if one is zero, this is automatic), so B_p|e_p. For nonzero signed e, LTE gives v_q((p^(q-1))^e-1)=w_p+v_q(|e|), also for negative e by inversion of a unit. If every nonzero e_p in the stripped product had this valuation >D, its finite product would be 1 modulo q^(D+1), contradicting D. This argument does not assume that individual logarithmic charges fail to cancel.

**Sufficient criterion:** If (3) gives D<6 and neither actual norm has any repeated p>n with w_p<=D, then the discriminant is nonsquare. More generally it suffices that every p>n with w_p<=D and nonzero e_p is either of odd e_p (already a witness) or has w_p+v_q(|e_p|)>D. Equivalently, failure to find an actual repeated prime satisfying the necessary conditions excludes square cancellation, *only if the exclusion is proved*, not merely if a search fails.

For the unstripped ratio, if d=v_q(U^(q-1)-1)<5 then (1) gives v_q((V/U)^(q-1)-1)=d. Thus global squareness forces a repeated prime of lift depth <=d even if the first Fermat quotient of u is zero; for example if u^(q-1)=1+q² b mod q³ with b!=1 mod q, then d=2. The first-depth case overlaps #307. Neither d<5 nor exclusion of the requisite repeated primes has been proved for all q.

## 3. Deep-lift mass in the above-degree collision set

Let C be the set of primes with odd valuation in both actual norms, as in #301. By #253/#301/#305, B_p is odd and p^B_p=1 mod q² for p in C. For integers m>=2, X>=1, and an odd divisor B of q-1, write t for the number of primes in C with B_p=B, w_p>=m, and p<=X. Then

    t(t+1)/2 <= B ceil(X²/q^m),                             (4)

where X may be taken integer. In particular for X<=q^(m/2), t(t+1)/2<=B. Proof: p^B=1 mod q^m by LTE and q∤(q-1)/B; there are exactly B solutions in the unit group modulo q^m (Hensel from the B roots modulo q). Unordered pairs with repetition have distinct integer products by unique factorization. All products are in this subgroup and <=X², and each residue has at most ceil(X²/q^m) positive representatives in this interval. This extends #301's pair-product idea to higher lift depth and allows above-degree primes. It is not an improvement on unrestricted depth-two large support.

Take m=6, X=q³. Then the logarithmic mass of ALL common odd primes p<=q³ of w_p>=6 is bounded by

    3 sqrt(2q) tau(q-1) log q = o(q).                       (5)

In fact sum over odd B|q-1 of sqrt(2B) suffices. For large p the interval (q²,q³] is genuinely included in (5). Assuming RH and Dirichlet GRH for the actual nontrivial squarefree-kernel character and assuming UV square but U nonsquare, #301 gives log mass of C∩(q²,infty) >= c1 q-O(q^(2/3) tau(q-1) log q)-O(1), c1=0.292162488880... . Subtract (5):

    sum_(p in C, p>q², (p>q³ OR w_p<6)) log p
      >= c1 q-O(q^(2/3) tau(q-1) log q)-O(1).              (6)

The same holds with V nonsquare, since under UV square the squarefree kernels agree. Thus, for all sufficiently large q under the stated RH/GRH, if either actual norm is nonsquare and all common odd primes above q² are <=q³ and lift to depth >=6, the discriminant is nonsquare. More generally a bound exp(c q) on the product in (6), for any fixed c<c1, suffices. This is an actual pointwise conditional criterion, not density. It identifies quantitatively where large common support must occur: shallow lifts or primes beyond q³. It does not eliminate either of those alternatives, nor the case of both norms square. It uses #301's analytic input, not a claimed improvement to the #283 seed conductor threshold.

## 4. Limits and handoff

The proof graph remains at exploration; no Target, Result, route, graph, status, or verification infrastructure edits. #311's stronger norm congruence is credited; #318's orbit-charge constraints differ from the signed two-sided stripped test. #315's depth staircase concerns the layer support and does not yield (4)-(6). #310's spectral barrier indicates why merely optimizing the existing absolute zero-sum bounds cannot close #283's constant gap. The necessary conditions here remain compatible with shared p>q² at depth 2 and unequal even valuations. They are not a complete proof.

First remaining mathematical goals: (i) prove individual nonsquareness for every hard q or bypass it; (ii) bound the actual shallow or very large common odd-prime product in (6), or prove the unconditional exclusion in section 2, including cases where the stripped quotient is 1 at available precision. These are independent obligations, not assumptions silently discharged. First formal goal: finite signed product witness in ZMod(q^k) units, LTE and unramified norm residue-degree divisibility, then the trace/log congruence (reuse #311) and pair-product injection. Exact local Python/SymPy verification of congruence via independent resultants for q=5,7,11,13,17,19,23 passed (q=5 is a control outside the q>=7 proof). Lean/lake/elan absent; fresh checkout, cache, project tests and verifier NOT RUN. Draft per AGENTS. No formal status claimed.

    python3 Yamamura/Research/check_prime_square_sixth_order_depth.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean valuation input

`Yamamura.Research.PrimeSquareSixthOrderDepth` compiled and kernel-replayed clean (signed even-factor extraction). Additionally `Yamamura.Research.LteValuationInput` kernel-checks the valuation inputs: `lcm(a,b) ∣ e ↔ a ∣ e ∧ b ∣ e` (the residue-degree constraint), even integer extraction `e = 2k`, factorization multiplicativity `(ab).factorization p = a.factorization p + b.factorization p`, and `(p^k).factorization p = k`. The ZMod-unit instantiation, actual LTE congruence, and norm valuation divisibility remain unformalized.
