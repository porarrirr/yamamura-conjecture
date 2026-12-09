# Linear trace alignment after actual relative norm projection

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549338501), #253/#301/#305/#312/#340/#341/#345/#346/#348/#352/#356/#360/#362/#366/#369/#370 and concurrent #377/#381–#384. Primary role: mathematical research. Credit #370 for the relative-power comparison and exact product/complex degree-prime valuations, #360/#369 for the direct trace correction, #366 for relative matching, #377/#381–#383 for exact parity extraction. The delta is trace alignment AFTER relative projection, its exact trace degree-prime valuation and all-depth lower bound. No priority on existing parity or direct-alignment results.

## 1. Actual values and an aligned lower-field index

Let q>=5 be prime, n=q², L=lcm(1,...,n), A=L(1+sum_{j=1}^n X^j/j). Put K=Q(zeta_q), E=Q(zeta_(q²)), K0=K^+, m=(q-1)/2, e=q-1. For primitive qth roots x,z, set
    a=A(x)^q, a'=A(x^-1)^q,
    b=prod_{y^q=z} A(y), b'=prod_{y^q=z^-1} A(y).
All four are actual critical powers or actual relative norms. Put r=aa', s=bb', T=r-s, S=a+a'-b-b',
    P=(a-b)(a-b')(a'-b)(a'-b').
In O_(K0) define H=(r,s), I=(T,P), J=(T,r S), where parentheses are sums of principal ideals. Products over the m Galois orbits of pairs of real primitive qth root classes define rational positive integer indices Hraw,Iraw,Jraw by taking absolute ideal norms. These are not the direct q versus q² cross indices: both entries now live in the lower field.

The exact identities are
    P=T²-ST(a+a')+r S²,
    I=(T,r S²), H=(T,r),
    I=H*((T)H^(-1)+(S)^2),
    J=H*((T)H^(-1)+(S)).
Indeed, at each prime ideal let h=min(v(r),v(s)), t=v(T), u=v(S). If t=h then all three ideals have valuation h. If t>h then v(r)=h. Thus
    v(J)=h+min(t-h,u), v(I)=h+min(t-h,2u).
In particular Hraw|Jraw|Iraw; Iraw/Jraw divides the product of the norms of (S). Mod p the aligned I,J have identical support: a genuine common zero of r,s, or a nonzero pair with the same unordered complex values (both trace and product equal). Taking a rational gcd of independent complex and real indices can count unrelated pairs; taking the ideal sum before taking norms cannot.

## 2. Exact trace degree-prime valuation

Use #370's notation in the q-local ring: C=1+q², u0=L/q² (unit), ell(X)=sum_{j=1}^{q-1}X^j/j, B=A/u0. In O_K, B(x)=C mod q³; in O_E, B(y)=C+q ell(z)+q²W(y), with W(y) in q O_E and relative trace of W zero. For clarity, grouping j=qt+r, 1<=r<q, gives W(y)=0 mod q by the geometric sum; grouping at x gives W(x)=0 mod q by q equal terms. The harmonic sum H_(q-1) is in q² Z_q, by reflection and the inverse-square sum modulo q. Expansion of the relative norm around C+q ell(z) cancels the linear term by trace zero and gives
    b/u0^q=(C+q ell(z))^q mod q^6 O_K.
Also a/u0^q=C^q mod q^4 O_K.

Write pi=z-1, v_pi(q)=e, ellbar=ell(z^-1). Reindex to obtain
    W0=(ell+ellbar)/q=sum_{j=1}^{q-1} z^j/(j(q-j)).
Its constant coefficient is 2H_(q-1)/q in q Z_q, its linear coefficient is H_(q-1) in q² Z_q, and its quadratic coefficient is 1/2 modulo q. Consequently W0=pi²/2 mod pi³, ell=-pi mod pi², ellbar=pi mod pi². In the binomial expansion of (b+b')/u0^q minus (a+a')/u0^q modulo q^4 the j>=3 terms vanish (q>=5). The linear and quadratic contributions are
    q³ [C^(q-1) W0 + ((q-1)/2) C^(q-2)(ell²+ellbar²)].
The bracket is -pi²/2 mod pi³. Since 3e+2<4e, this proves the NEW exact trace valuation v_pi(S)=3e+2 for every x,z. The sign from the chosen S is immaterial. #370's product computation likewise gives v_pi(T)=3e+2, and its four complex differences all have v_pi=2e+1. Hence T,S nonzero, r and s q-units, and both J,I have local valuation 3m+1 in the real field (pi-valuation divided by 2). Total ramification gives
    v_q(Jraw)=v_q(Iraw)=m(3m+1).
Define J0=Jraw/q^(m(3m+1)), I0=Iraw/q^(m(3m+1)), H0=Hraw (already q-unit).

## 3. Simultaneous all-depth bounds

With K_c,K_r as in #370 (its stripped complex and real relative cross indices),
    H0 | J0 | I0 | gcd(K_c,K_r).
Proof: I divides the norms of (T) and (P) in the sense of integer norm divisibility. The orbit products of these principal norms are precisely the cross indices of #370 before stripping (all four oriented complex differences counted once per real pair). At a band-one prime p!=q the reduction A=t X^h gives a=a'=t^q and b=t^q z^h, b'=t^q z^-h. Thus P is a unit there (z order q, h a p-power); no band-one factor survives I. The exact q stripping above then gives the claimed divisibility. J0 further divides I0 by the local formulas.

At p!=q in the unramified splitting field let c_x=v_p(A(x)A(x^-1)) on real lower classes, d_y=v_p(A(y)A(y^-1)) on real upper classes. For each pair of real lower classes x,z, the H valuation equals
    min(q c_x, sum_{[y^q]=[z]} d_y)
      >= sum_{[y^q]=[z]} min(c_x,d_y).
The inequality follows by bounding the sum independently by both arguments of min. Summing over all lower pairs, using ideal-norm multiplicities, gives
    v_p(H0) >= sum_{[x],[y]} min(c_x,d_y)
             >= min(f_upper^+ v_p(U), f_lower^+ v_p(V)).
Here U=R_q, V=R_(q²) are the exact norms; the last inequality follows by grouping Frobenius orbits and using sum_i min(a_i,b)>=min(sum_i a_i,b) twice. No simplicity or splitting assumption. Thus the direct actual common-zero index divides H0. If UV square and D=sf(U)=sf(V), then by #253/#305 the common odd primes have f=ord_q(p)=ord_(q²)(p) odd, hence
    prod_{p|D} p^(f²) | H0 | J0 | gcd(K_c,K_r).
Combine with #340's full-order content constraint, #369's direct trace-aligned bound, #366's matching lcm, and #377/#381–#383's exact parity indices. The split sector has f=1 and p=1 mod q², the nonsplit sector f>=3. This integration retains the full f² lower bound, but does not manufacture an independent lower bound on log D. In particular #301's analytic mass bound cannot be used as an unconditional contradiction.

## 4. Explicit D=1 exclusion on a Band-2 family

As a separate application of the existing leading-band method (#283/#312), if 2*11^h<=q²<3*11^h, q>11, then modulo 11 the actual A is a unit times H_2(X^(11^h)), H_2(X)=X+X²/2. The power permutes primitive q and q² roots. All scaling exponents are even, and the product of roots is 1. Consequently the Legendre signs of U,V are those of
    ((-2)^q-1)/(-2-1), ((-2)^(q²)-1)/((-2)^q-1).
The element -2=9 modulo 11 has order 5. For q=1,2,3,4 mod 5, respectively, signs are (+,+),(-,+),(+,-),(-,-). For q=4 mod 5 this excludes D=1 even when the total is locally square; if cancellation holds, chi_11(D)=-1. For q=2,3 mod 5 the total is already a nonsquare. No priority claimed on these fixed-band witness families. Infinitely many hard q=4 mod5 in this band exist: log_2(11) is irrational, so infinitely many h have 2*11^h/2^k in (1.25,1.4) for an integer k. Their Band-2 interval contains the full hard quarter [1.5*2^k,1.75*2^k). The prime number theorem for the fixed progression 4 mod 5 supplies primes in the square-root interval for all sufficiently large such k. This is not an assertion that every hard q lies in this family.

## 5. Limits and verification

No uniform bound on H0/J0 at exp(O(q)) scale, no all-q exclusion of D=1, no proof of UV nonsquare on every hard prime square, no new finite degree frontier. The theorem is a mathematical candidate with a Lean elementary identity only. The latest concurrent parity matching PRs #377/#381/#382/#383 already give exact odd support; this work does not duplicate their priority or assert improvement on the exact support identity. No graph/STATUS/Target/Result/route/verifier changes.

Local Python checker (standard library) passed 296 complex-pair modular checks for q=5,7,11,13 at precision q^4, including the trace and product valuations, plus the four exact mod-11 sign rows. An exploratory split-prime scan did not find a strict actual separation between the relative rational gcd and its alignment; no strictness example is claimed. Lean 4.36.0 now compiles `Yamamura.Research.RelativeLinearTrace`: kernel-checked synchronized four-factor identity, trace-square factor arithmetic, exact first q-adic stripping dimensions, and replay dimensions. Relative upper-to-lower norm projection, q-adic trace/product expansions, prime-ideal valuations, common-zero index bridge, character sign rows, and collision-kernel extraction remain unformalized. Local verification: PASS standard-library modular checker (296 complex-pair checks at `q=5,7,11,13`, four exact mod-11 sign rows); PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` result recorded below after the run; draft per AGENTS.md. First remaining formal goal: q-adic trace expansion and prime-ideal valuation bridge. First unresolved mathematical goal: uniform actual weighted common odd mass bound or independent private odd witness, plus remaining D=1 cases. Replay:
    python3 Yamamura/Research/check_relative_linear_trace.py
    lake exe cache get
    lake env lean Yamamura/Research/RelativeLinearTrace.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.RelativeLinearTrace` now compiles under Lean 4.36 and is kernel-checked: the synchronized four-factor cross-resultant identity and trace-square factor containment. Registered as graph node `relative-linear-trace-input`. q-adic trace expansion `v_pi(S)=3(q−1)+2`, the ideal valuation bridge, and exact q stripping remain unformalized.
