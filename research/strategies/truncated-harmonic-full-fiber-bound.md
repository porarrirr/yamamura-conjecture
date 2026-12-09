# Incomplete-block Euler multiplicity and stronger small-prime primitive support

Refs #1 (target, exploration), #2/#53 (leading-digit reduction), #69/#74/#76/#84 (full-fiber methods). Primary role: mathematical research. Candidate; no formal/linked promotion or target/graph change.

## Claim 1: arbitrary truncated harmonic polynomial

Let p be prime, 1<=m<p, H_m(X)=sum_{j=1}^m X^j/j over F_p. Let d be prime to p, L|d, z primitive of order d and y=z^L. Suppose [F_p(z):F_p(y)]=L. Put b=[F_p(y):F_p]=ord_{d/L}(p), with b=1 for d/L=1. Write m=Lh+t, 0<=t<L.

If H_m(z)=0 then m>=L and, for each nonempty residue group below,

    t*b <= h              (if t>0),
    (L-t)*b <= h-1.

More precisely the first left side gains an extra b when y!=1 and y^(h+1)=1, and the second gains an extra b when y!=1 and y^h=1. These bounds apply to odd residue degrees as well as even ones; no inversion stability assumption is used. In particular

    L*b <= h-1            if t=0,
    L*b <= 2h-1           if t>0.

## Proof

The relative degree assumption makes X^L-y the minimal polynomial of z over F_p(y). Thus H_m vanishes on the entire fiber above y, whose L roots are distinct since p does not divide L. Grouping exponents, and dividing H_m(z) by z, gives a degree-(L-1) polynomial in z with block coefficients

    R_r(Y)=sum_{j=0}^{M_r-1} Y^j/(Lj+r), 1<=r<=L,
    M_r=h+1 if r<=t, and h otherwise.

The block coefficients at y all vanish. If m<L, a nonempty block is a nonzero constant, a contradiction. Hence L<=m<p.

Fix a nonempty group J of residue indices of a common block length M>0. Write s=|J| and define E=L Y d/dY,

    P(T)=prod_{r in J}(T+r),
    B(Y)=sum_{j=0}^{M-1} Y^j / P(Lj),
    P_r(T)=P(T)/(T+r).

All denominators are nonzero, since 1<=Lj+r<=m<p. The roots -r of P are distinct. Coefficient comparison gives P_r(E)B=R_r and P(E)B=G_M=1+Y+...+Y^(M-1). By evaluation at the distinct points -r, the polynomials P_r form a basis of polynomials of degree <s. Consequently the simultaneous vanishing of the R_r(y) is equivalent to E^i B(y)=0 for 0<=i<s. Since Ly!=0, the triangular relation of Euler and ordinary derivatives gives multiplicity at least s. All derivatives needed are below characteristic p: s<=L<=m<p, and deg B=M-1<p. If s exceeds the degree then vanishing is already impossible.

Because P is monic, under these vanishing conditions E^s B(y)=G_M(y). Thus the multiplicity is exactly s when G_M(y)!=0, and at least s+1 otherwise. In the latter case y!=1, y^M=1 (M<p); differentiating P(E)B once gives E^(s+1)B(y)=E G_M(y)!=0, so multiplicity is exactly s+1. If G_M(y)=0 and the degree bound has not already contradicted the assumption, s+1<=M-1<p. This justifies the derivative/multiplicity relation in positive characteristic.

B has degree exactly M-1, and its coefficients are in F_p. The b distinct conjugates of y therefore have the same multiplicity. Hence b*(s+[G_M(y)=0])<=M-1. Applying this to J={1,...,t} with M=h+1 and J={t+1,...,L} with M=h proves Claim 1. Unlike #76, the two blocks have potentially unequal lengths, and the vanishing of G_M at y is not assumed.

## Claim 2: improved Teichmuller threshold below the degree

Let q be an odd prime, a>=1, n=q^a, A=lcm(1,...,n) F_n, and R=Res(Phi_n,A). For every prime p<=n dividing R,

    p != q, and p^(q-1) == 1 mod q^(floor(3a/4)+1).

This strictly strengthens the prior small-prime threshold floor(a/2)+1 in #53/#69. It does not assert this strengthened threshold for p>n.

Proof: p=q is excluded by the monomial reduction of A modulo q. For p!=q, let p^e<=n<p^(e+1), m=floor(n/p^e). By #2/#53, a common primitive root z is a zero of H_m, since A reduces to a nonzero scalar times H_m(X)^(p^e). In particular ord_n(p)<=m-1 (strip the factor X), and m<=min(p-1,n/p)<sqrt(n): if p<=sqrt(n) use m<p, otherwise n/p<sqrt(n). Put b=ord_q(p), k=v_q(p^b-1).

We recall the short exclusion of b=1,2 independently. If k>=a and b=1 then p>=n+1, impossible; if b=2 then p>=n-1, so m<=1, impossible. If k<a and b=1 then p>=q^k+1 gives m<n/q^k=q^(a-k)=ord_n(p). If b=2 then p>=q^k-1 and 2p>q^k, giving m<=n/p<2q^(a-k)=ord_n(p). Thus b>=3.

For k>=a the desired bound is automatic. For k<a, LTE gives ord_n(p)=bL with L=q^(a-k), and ord_{q^k}(p)=b. Hence [F_p(z):F_p(z^L)]=L and Claim 1 applies. In both remainder cases it gives bL <=2h-1, where h=floor(m/L); multiplying by L gives bL^2<=2m-L<2sqrt(n). Since b>=3, necessarily L^2<sqrt(n), i.e. k>3a/4. Finally v_q(p^(q-1)-1)=k because b|q-1 and q does not divide (q-1)/b. This proves Claim 2.

## Strict example and exact checks

q=31, a=4, n=923521, p=6287, b=3, k=3, L=31, m=146=31*4+22. The old bounds bL=93<=m-1 and k>=floor(a/2)+1 permit this pair. The long-block bound 22*3<=4 is impossible. An independent modular gcd computation of H_m/X with X^n-1 and X^(n/q)-1 gives degree zero in each case, confirming absence of primitive roots. This is a genuine support exclusion, not an odd-valuation discriminant witness.

Replay: python3 Yamamura/Research/check_truncated_harmonic_full_fiber.py (Python 3.13.5, stdlib only).

Executed 1652 fiber grids, 2674 exact block-transform checks, including 750 nonconstant block gcds, 52 extra-multiplicity cases, six nonconstant full-fiber gcds for L>1. Each group is checked by coefficient identities and independent ordinary-derivative gcds; substituted full-fiber gcd divides H_m/X. Also independently verify the strict example via modular exponentiation and gcd. Wall 1.05 s, reported max RSS 96008 KiB. Initial replay found a normalization mismatch in the L=1 gcd check; monic normalization fixed the checker; no theorem alteration was needed.

Lean/lake/elan absent and git DNS failed in this environment. Lean/cache/repository tests/verifier NOT RUN; candidate only. First formal obligation: over a field of characteristic p>m, prove the two coefficient identities for each equal-length residue block, then the deleted-pole basis, derivative multiplicity, and LTE specialization. Next commands from repo root:

    python3 Yamamura/Research/check_truncated_harmonic_full_fiber.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Remaining obstacle

The result reduces the possible prime support of primitive cyclotomic norms, especially for higher prime powers, without assuming an even Frobenius orbit. It cannot by itself certify an odd valuation or negative local character of the FULL discriminant, and it does not control cancellation at split primes above n. A next mathematical step is to exploit the explicit transforms B for odd-degree common roots and their norm gcds, or find a global odd valuation with a proof of isolation. No final theorem, graph or selected route changes.
