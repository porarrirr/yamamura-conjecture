# Full private-prime rank for every fixed integer power

Refs #1 (target/exploration), #141, #150, #156, concurrent #161, #2/#49/#63/#108. Primary role: mathematical research. Candidate, not a target proof. Candidate; the seed constant mod-8 nonsquare obstruction is Lean verified, while cyclotomic Mobius products are not. The squarefree h=2 trick was independently submitted in #161 while this task ran; credit that overlap. The new delta is the h>=2 generalization, removal of the #150/#156 dependencies (only the gap lemma of #141 is needed), and a common rational-slope transfer including odd h.

## 1. Exact claim

Fix an integer h>=2. For every odd s>1, put C_(s,h)=(2^(s^h)+1)/3. There exists a prime l with odd valuation in C_(s,h) that divides no C_(u,h) for any positive odd u<s. More precisely, l can be chosen primitive of order 2m, where m|s^h and ceil(v_q(m)/h)=v_q(s) for each prime q|s. Consequently all these squareclasses are jointly independent over F_2 (triangular argument using the largest seed in a finite product).

The proof is conditional on the explicit square-root gap lemma of #141, which is a mathematical candidate not yet integrated in Lean: if r>1 is odd squarefree and k>=r, Phi_(2r)(2^k) is nonsquare. Its proof uses the exact dyadic denominator of the reciprocal square-root Taylor polynomial and a Cauchy bound. No adjacent pairing or local character filter is required.

## 2. Two-index argument

Write r=rad(s), p=max prime divisor of s, a=v_p(s), t=s/p^a, M=s^h. For any odd m with rad(m)=r, the substitution identity gives Phi_(2m)(2)=Phi_(2r)(2^(m/r)). Hence the gap lemma applies whenever m>=r^2.

For an odd prime l, the LTE/Mobius formula gives v_l(Phi_N(2))=0 unless N=ord_l(2) or N=ord_l(2)*l^j for j>=1; in the latter case the valuation is exactly one. Indeed write v_l(2^d-1)=0 if f=ord_l(2) does not divide d, otherwise v_l(2^f-1)+v_l(d/f), and sum against the Mobius function over d|N. The constant term survives only at N=f, and the valuation term only when N/f is a positive l-power. All cyclotomic values here are odd. At index 2m with rad(m)=r the only possible nonprimitive prime is p: if l<p then ord_l(2) would be divisible by p, contradicting ord_l(2)<=l-1.

First try m=M. Since M>=r^2, Phi_(2M)(2) is nonsquare. If ord_p(2) != 2t^h, there is no nonprimitive prime, so an odd valuation is primitive.

If ord_p(2)=2t^h and t=1, then p=3, s=3^a. The exact nonprimitive valuation is one. The substitution base 2^(M/r) is divisible by 8, so Phi_(2M)(2)=1 mod8 and Phi_(2M)(2)/3=3 mod8. The quotient is nonsquare and all its prime factors are primitive.

Suppose ord_p(2)=2t^h and t>1.

* If h=2 and s is squarefree, set m=s. The product identity Phi_(2s)(2)=prod_(d|s)(1+2^d)^mu(s/d) shows Phi_(2s)(2)=3 mod8: only d=1 contributes a factor different from 1 mod8, and mu(s)=+/-1. The possible nonprimitive p would require ord_p(2)=2t, incompatible with 2t^2. Thus this entire factor has only primitive prime divisors and is nonsquare. This is the independent overlap with #161.
* Otherwise choose a prime q|t with M>=q r^2 and set m=M/q. Such q exists: if h>=3 then M/r^2>=s>=q; if h=2 and a>=2 then M/r^2>=p^2>q for any q|t; if h=2, a=1 and s is nonsquarefree then some q|t is repeated, and M/r^2>=q^2. In every case m>=r^2, so the gap lemma applies. A nonprimitive p would require ord_p(2)=2t^h/q, impossible. Hence an odd valuation is primitive. In particular repeated largest primes no longer require the adjacent factor argument of #150.

In each case m|s^h and ceil(v_q(m)/h)=v_q(s): lowering one exponent ha to ha-1 retains the ceiling for h>=2, as does m=s for squarefree h=2. A primitive prime l has l>=2m+1>s and hence l!=3. It divides 2^(s^h)+1, because s^h/m is odd and 2^m=-1 mod l. All other factors of 2^(s^h)+1 cannot contribute additional l-valuations except at index 2m*l^j; such indices do not divide 2s^h since l>s. Thus its valuation in C_(s,h) is exactly its odd valuation in Phi_(2m)(2). If it divided C_(u,h), then m|u^h, so the ceiling condition implies s|u, impossible for u<s. This proves the claim.

## 3. Actual band-two transfer for arbitrary h

Let c=(h+1)/h; 2<c^h<3 by the binomial expansion and the geometric upper bound on sum 1/j!. Fix an odd prime P>=5 not dividing h. For each odd seed s>1 choose positive k divisible by 4h*ord_(4h)(P) (P is coprime to 4h). The geometric sum (P^k-1)/(P-1) is divisible by 4h, by grouping into blocks of length ord_(4h)(P). Thus the integer

  x=s+c(P^k-1), n=x^h

satisfies x=s mod 4(P-1), n=s^h mod P-1 and mod 4. For sufficiently large k, 2P^(hk)<=n<3P^(hk). Also x=s-c mod P, so P does not divide n unless P|(hs-h-1).

The published derivative/resultant identity and the candidate band-two congruence (#2/#49/#151) give the local discriminant character, when the unit is nonzero, as the character of

  E_(s,h) = (-1)^((s^h-1)/2) (s-c)^h C_(s,h).

Indeed the scaling exponent hk(n-1) is even, 2^(n-1) is a square, and the normalized unit is n*(-1)^((n-1)/2)*(2^n+1)/3 up to a square. For even h the class of E is just C. For odd h>=3 our selected m>=s^(h-1) in all cases. The private prime l>=2m+1>hs, since 2s^(h-2)>h for s>=3,h>=3. It therefore divides neither h nor hu-h-1 for any positive odd u<=s with u>=3. It also does not divide C_(u,h) for u<s. This preserves the triangular independence of all E_(s,h), including odd h. The sign for odd h is retained; no assumption n=1 mod4 is necessary for this unit formula.

For every fixed finite set of J distinct odd seeds and fixed h>=2, the multiquadratic field of the E classes has degree 2^J. By quadratic reciprocity and the prime number theorem in arithmetic progressions (or Chebotarev), each prescribed sign pattern has relative prime density 2^(-J). Remove finitely many primes dividing denominators, seed constants or hs-h-1. Each negative sign certifies the corresponding entire sufficiently large exponent progression via band two. In particular the density of primes admitting all J families is 2^(-J), and that of primes admitting at least one is 1-2^(-J). These are densities of primes for shifted families, not a density theorem for arbitrary prescribed degrees. For odd h the n=3 mod4 cases are already easy by the real sign.

## 4. Verification, limitations and handoff

Local Python 3.13.5 standard-library-only replay: `python3 Yamamura/Research/check_private_power_seed_rank.py` PASS (101 exact nonsquares, 2907 earlier-seed gcds, 7 exceptional order/index audits including large true exceptions, 404 low-index mod-8 controls, 686 rational-slope congruence controls; 12.41 seconds, 96028 KiB RSS). Huge exceptional cyclotomic values were not evaluated. Congruence controls test the compressed unit, not the full polynomial resultant.

Lean/lake/elan unavailable, git ls-remote failed DNS. Lean, cache, repository tests and verifier NOT RUN. First formal obligation: Mobius product modulo 8 and the LTE prime support formula; then ceil(v/h) divisibility, the #141 square-root gap, band-two transfer and prime-density theorem. Next commands:

    python3 Yamamura/Research/check_private_power_seed_rank.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No formal/linked promotion, graph, active route or Target edit. The pointwise discriminant nonsquareness remains unresolved: the private prime is generally too large for the admissible band and the independent sign patterns do not prove existence of a negative sign for each fixed n.
