# Cyclotomic norm unit projection and mixed-conductor descent

Refs #1 (target/exploration; scope comment 7541911881), #53/#62/#69/#73/#80/#96/#122/#149/#151/#168, #141/#162/#164/#201. Primary role: mathematical research. No selected route or graph change.

Write F_n=1+sum_{k=1}^n X^k/k, L=lcm(1,...,n), A=L F_n, R_d=Res(Phi_d,A) for 1<d|n. The question's normalized G_n is A in this notation; reserve g_m=(X^m-1)/(X-1). The factors R_d are positive nonzero integers by conjugate pairing and known nonvanishing (#151). For n an odd square, disc(F_n)=n L^(1-n) P_n, P_n=prod R_d, so the rational squareclasses agree.

## 1. Unconditional unit projection through all ramified layers

For an odd prime p and positive integer C put u_p(C)=C/p^v_p(C), and chi_p(C)=(u_p(C)/p). For every d divisible by p,
    chi_p(R_d)=+1.
This holds with no bound on v_p(R_d), no nonsingularity hypothesis, and even for an arbitrary positive nonzero norm from Q(zeta_d).

Proof: for any prime ell != p, write d=ell^j d0 with ell coprime to d0. Every prime of Q(zeta_d) above ell has residue degree f=ord_{d0}(ell), with convention ord_1=1. The norm valuation is f times the sum of valuations at these primes (ideal factorization, also valid in the ramified case). If v_ell(R_d) is odd, f is odd. Since p|d0, ord_p(ell) divides f, hence (ell/p)=+1. By multiplicativity of the Legendre symbol on the prime factorization of the positive p-free part, chi_p(R_d)=1. No assertion of even p-valuation is required. Equivalently, one can descend via norm transitivity to Q(zeta_p), a totally ramified local extension: the uniformizer 1-zeta_p has norm p and the norm of a local unit reduces to a (p-1)-st power.

Consequently, for n=p^a m, p coprime to m,
    chi_p(P_n)=chi_p(Res(g_m,A)).
In particular a negative unit character of the tame resultant proves the actual discriminant nonsquare for any odd square n, regardless of every singular wild layer, their valuations, or cross-layer collisions. This differs from the full local squareclass transfer of #40/#80/#122, which also studies valuation parity but needs hypotheses on deeper fibers. The present identity gives the unit character alone unconditionally. For prime-power degrees n=p^(2k) the tame product is empty and the p-free unit character is +1; in fact A reduces to a monomial modulo p, so v_p(P_n)=0. The degree prime itself cannot witness.

## 2. Explicit singular-root infinite square families

Let m>1 be an odd square, p>m prime, and n=m p^(2k), k>=1. Let H_m=sum_{i=1}^m X^i/i in F_p[X]. Since p^(2k) is the largest p-power <=n, A reduces modulo p to c H_m^(p^(2k)), c=L/p^(2k) mod p nonzero. Thus Res(g_m,A) mod p = c^(m-1) Res(g_m,H_m)^(p^(2k)). If Res(g_m,H_m) is a nonzero nonresidue, the projection proves disc(F_n) nonsquare for ALL k>=1, even if H_m(1)=0 (in which case every wild root-one factor is singular). The same argument works for general n=p^a m, n odd square, with H_floor(n/p^e), e=floor(log_p n), provided the tame resultant is a nonzero nonresidue. No interval restriction on the witness p relative to n is imposed by the projection; the explicit families use p>m to fix the leading digit.

Deterministic replay found the following pairs, all with H_m(1)=0, nonzero displayed tame resultant, and negative Euler criterion:

| m | p | Res(g_m,H_m) mod p | first k>=1 in third dyadic quarter |
|---:|---:|---:|---:|
|9|7129|2860|1|
|25|312408463|64848513|7|
|49|23982193|524101|1|
|81|88493|61546|4|
|81|2845201|1706552|5|
|225|439|407|5|
|361|397|358|1|
|529|397373|375735|3|

The 9,7129 family already appears in #149; credit it as a control. The general proof needs neither the depth assumptions nor a harmonic-tree calculation. The other pairs are explicit applications; no assertion of priority over all concurrent PRs. For each pair infinitely many k land in the hard dyadic quarter: log_2(p^2) irrational by unique prime factorization, so fractional parts of log_2(m)+k log_2(p^2) are dense and recur infinitely often in (log_2(3/2),log_2(7/4)). Example n=361*397^2=56896849, directly certified by p=397 despite root-one singularity. The other small hard example n=9*7129^2=457403769 is the known control. These are not all odd square degrees.

## 3. Exact valuation projection, any odd square degree

For any prime ell and n, write n=ell^a prod_{q!=ell} q^a_q. Define
    M_ell=ell^a prod_{q!=ell, ord_q(ell) odd} q^a_q.
For every d|n the residue degree at ell is odd iff d|M_ell: ord on an odd prime power differs from ord on the prime by an odd power of that prime, and the order on coprime moduli is the lcm. (Here n is odd.) Therefore
    v_ell(P_n) = v_ell(Res(g_(M_ell),A)) mod 2.
This is an exact parity projection, including ell|n; it is not a unit identity. In particular, an odd primitive valuation at ell requires M_ell=n. At such a prime it does not isolate the maximal factor from smaller ones. In a hypothetical square P_n all these projected valuations must be even. This complements the unit projection when ell|n, and is a precise restriction on possible collision partners.

## 4. General mixed-conductor primitive support (extends #69)

For every odd n>1, d>1 dividing n, and prime ell not dividing d with ell|R_d, let B=ord_rad(d)(ell) and c=gcd(d,ell^B-1). Then
    (d/c)^2 < n.
In particular for a square n and d=n, c>sqrt(n). This is a restriction on EVERY prime divisor, not just odd valuations. Together with section 3 it restricts maximal-index odd-valuation witnesses to primes of odd order modulo rad(n) whose simultaneous lifting defect is large.

Proof: put J=d/c. For each prime q|d let t_q=v_q(ell^B-1)>=1. Odd-prime LTE gives ord_d(ell)=B prod_{q|d} q^max(0,v_q(d)-t_q)=BJ. Indeed ord_d is a multiple Bk and d|ell^(Bk)-1 iff k is divisible by that product. ord_c(ell)=B because rad(d)|c and c|ell^B-1. Thus if z is a primitive dth root in the residue field, y=z^J has order c and [F_ell(z):F_ell(y)]=J. If J=1 the bound is immediate.

If ell<=n, use the leading digit m0=floor(n/ell^e), e=floor(log_ell n), and A mod ell = unit * H_m0^(ell^e). A common primitive root then has degree BJ<=m0<sqrt(n) since m0<ell and m0<=n/ell. This proves the result even if ell divides n but not d.

If ell>n, denominators are invertible. Write n=JM. In the relative basis 1,z,...,z^(J-1), vanishing F_n(z)=0 forces B_r=sum_{h=0}^{M-1} y^h/(r+Jh)=0 for r=1,...,J-1. As in #69, clearing denominators gives a polynomial in r of degree <=M-2 (sum y^h=0 because y!=1 and y^M=1). It is nonzero because at r=0 only the h=0 term survives, with value prod_{i=1}^{M-1} Ji !=0 mod ell. Hence J-1<=M-2, i.e. J^2<n. This extends the prime-power argument of #69 to mixed conductors without assuming independent Frobenius lifts. Split primes have J=1; no exclusion of their collisions is implied.

## 5. Why the requested complete proof does not yet follow

#141/#162/#164/#201 concern auxiliary values C_s=(2^(s^2)+1)/3 or related cyclotomic values, not R_d. Their private primes/independent squareclasses do not imply the same for R_d. The bridge in #151 uses admissible band primes and cannot be applied to arbitrary auxiliary primitive divisors. In fact #62 and #73 refute a universal primitive/imprimitive odd-valuation isolation claim even for actual square-degree norms; #73 has n=7^6, ell=1411789, both R_(7^6) and R_(7^5) of valuation one, with all other layers units. Total valuation is two (unit nonsquare there). The counterexample is outside the hard third quarter, so does not refute a claim restricted to that quarter. Section 1 proves a different kind of noncancellation for all ramified p, and section 4 restricts nonsplit maximal support. Neither yields existence of a private prime or a nonresidue unit at some prime for EVERY hard square. In particular prime-square and prime-power cases need an external prime; for general mixed n, all degree-prime projections could be +1. No proof or refutation of Yamamura is claimed.

## Verification and handoff

Python 3.13.5 / SymPy 1.14.0 standalone equivalent replay: eight deterministic trial-division primality checks and modular multiplication determinants independently cross-checked with polynomial resultants, eight harmonic singularities, eight negative Euler criteria, eight exact hard-quarter hits; 47 exact individual norm unit checks for odd 3<=n<=45 and p|d, including 3 singular norms. No full resultant at the huge tower degrees was computed; the proof transfers the finite checks. Replay: python3 Yamamura/Research/cyclotomic_unit_projection.py. Lean/lake/elan unavailable; cache, repository tests, and verifier NOT RUN. First formal goal: cyclotomic prime ideal residue degree and norm-valuation parity, then Legendre multiplicativity and tame resultant reduction. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Keep at candidate status. No changes to Target, Result, graph, route or verifier.
