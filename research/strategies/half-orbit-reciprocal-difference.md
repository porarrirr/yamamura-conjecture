# Maximal odd Frobenius orbit exclusion by reciprocal harmonic coefficients

Role: mathematical research; #1, target/exploration. Extends the prime-multiplier maximal-odd-order exclusions of #119/#120 to general leading digits and prime-power cyclotomic orders; complements #79/#83/#153/#154. These are mathematical proof candidates, not Lean-verified declarations. No graph/target/route edits.

## Statements

Let q>=7 be prime, q=3 mod 4, d=q^a (a>=1), L=q^(a-1), p>=5 a prime with p!=q, 1<=m<p, and suppose ord_d(p)=phi(d)/2=(q-1)L/2 (odd). Write H_m(X)=sum_{j=1}^m X^j/j, h=H_m/X over F_p.

A. If d=q, gcd(h,Phi_q)=1 for every m<=q-3 and also for m=q. For m=q-2, a singularity requires p|(m(m-1)+2), so there is at most one such prime p>m. For m=q-1, singularity requires sum_{j=1}^m 1/j^2=1-1/m in F_p. These last two tests are necessary, not sufficient.

B. For a>=2, gcd(h,Phi_d)=1 if m<=d-3L-4, or if m=d and (q-3)L>=7. The latter overlaps some relative-degree/Cauchy exclusions; the proof here is independent and does not rely on a field tower. The prime result A is substantially sharper for L=1.

C. For n=q^2 and any prime p with q<p<=n and ord_q(p)=(q-1)/2, the nonramified leading-digit polynomial H_floor(n/p) cannot vanish at a root of order q. If additionally p^(q-1) != 1 mod q^2, it cannot vanish at any nonidentity n-th root. Thus such primes are nonsingular in the compressed resultant of #2/#151. This last conclusion is not a nonresidue claim; e.g. n=49,p=11,m=4 is a strict exclusion beyond the raw degree bound ord_q(p)<=m-1.

## 1. Reciprocal product

Write h*(X)=X^(m-1)h(1/X), P=h h*. The order hypothesis gives precisely two Frobenius orbits on primitive d-th roots. Inversion interchanges them because the orbit subgroup has odd order and does not contain -1. If h vanishes on one orbit, h* vanishes on the other, so Phi_d divides P. When m=d, H_d'=G_d=(X^d-1)/(X-1), hence every such zero of H_d (and h) is at least double. Inversion preserves multiplicity away from 0, and Phi_d^2 then divides P. All roots are distinct because p does not divide d.

Writing H(t)=sum_{j=1}^t 1/j, coefficient convolution gives, for 1<=t<m,
   
    (m-t) P_[t-1] = H(t)+H(m-t)-H(m).

Indeed sum_{i=1}^t 1/(i*(m-t+i)) telescopes by partial fractions. Also P is palindromic and P_[m-1]=sum_{j=1}^m 1/j^2.

## 2. Prime order: central coefficient contradiction

If Phi_q divides P, write P=Phi_q Q, deg Q=R=2m-q-1. Negative R is impossible since P is nonzero. Because Phi_q=1+X+...+X^(q-1), all coefficients P_[k] for R<=k<=q-1 equal Q(1). If m<=q-3, the indices m-2,m-3,m-4 lie in that interval; degree feasibility ensures m>=4. In particular their three values are equal. Explicitly they are

    P_[m-2] = 1-1/m,
    P_[m-3] = (3/2-1/m-1/(m-1))/2,
    P_[m-4] = (11/6-1/m-1/(m-1)-1/(m-2))/3.

First equality yields A=m^2-m+2=0 in F_p. The other yields B=7m^3-21m^2+32m-24=0 after clearing denominators. The identities

    B-(7m-14)A=4m+4,
    4A-(m-2)(4m+4)=16

give 16=0, impossible in odd characteristic. For m=q-2, the first two indices still lie in the plateau, giving the claimed A=0. Since A<m^2 and the product of two distinct primes >m exceeds m^2, at most one can occur. For m=q-1 the center m-1 and adjacent m-2 lie in the plateau, giving the stated harmonic-square constraint.

If m=q, Phi_q^2 divides P of exactly its degree. Comparing constant terms gives P=Phi_q^2/q; comparing the coefficient of X gives 1/2+q/(q-1)=2, i.e. q=3 mod p. This contradicts p>q>=7. This endpoint is an independent short proof of the previously known maximal-orbit prime-multiplier obstruction.

## 3. Prime-power order: finite differences on sparse coefficient blocks

Now Phi_d=1+X^L+...+X^((q-1)L). For m<d, divisibility by Phi_d gives Q of degree R=2m-2-(d-L); assume R>=0, since otherwise impossible. For R<=k<=d-1, P_[k] depends only on k mod L: it is the sum of the coefficients of Q in that residue. In fact every nonnegative index of Q congruent to k mod L contributes, because k>=R and k<=d-1.

Use the forward difference Delta_L S(t)=S(t+L)-S(t), with S(t)=H(t)+H(m-t)-H(m). The displayed coefficient formula implies Delta_L^2 S(t)=0 and Delta_L^2 S(t+1)=0 for every integer t in

    R+1 <= t <= m-2L-2.

All involved indices are in the plateau and t+1+2L<m. Subtraction gives Delta_L^2(1/(t+1)-1/(m-t))=0. All denominators are in [1,m], hence nonzero mod p. The standard second-difference partial fraction identity gives

    (t+1)(t+1+L)(t+1+2L) = (m-t)(m-t-L)(m-t-2L).

The difference of these cubics has leading coefficient 2. There are exactly d-m-3L integers in the t interval, all distinct modulo p. If m<=d-3L-4, this produces at least four distinct roots of a nonzero cubic, contradiction.

When m=d, write P=Phi_d^2 Q, deg Q=2L-2. For k=jL+r, 0<=r<L, 0<=j<=q-1, the coefficient is

    P_[k]=(j+1) Q_[r] + j Q_[L+r],

with absent Q coefficients interpreted as zero. This follows from the triangular initial coefficients of Phi_d^2, including j=0. Along every residue modulo L this is affine in j. Therefore S(t) is quadratic along steps L on 1<=t<m, and Delta_L^3 S(t)=Delta_L^3 S(t+1)=0 whenever 1<=t<=m-3L-2. Subtract to obtain Delta_L^3(1/(t+1)-1/(m-t))=0. Third differences are respectively -6L^3/A and +6L^3/B, with

    A=product_{j=0}^3 (t+1+jL),
    B=product_{j=0}^3 (m-t-jL).

The difference equation gives A+B=0. This polynomial has degree four with leading coefficient 2; p>=5 and p!=q ensure 6L^3 is nonzero. If (q-3)L>=7, at least five distinct residues t satisfy the equation, impossible. This proves B.

## 4. Square-degree consequence

For p>q, m=floor(q^2/p)<q. For odd p and q>=7, m<=q-2. If m=q-2, p<=q^2/(q-2)<q+3 and therefore p=q+2. Then m=p-4, so m(m-1)+2=22 mod p; a prime p>=9 dividing 22 would have to be 11, giving q=9, contradiction. Statement A excludes every lower-order q singularity. If p^(q-1)!=1 mod q^2, the order modulo q^2 equals q times the order modulo q, since the reduction kernel has order q and the order cannot remain (q-1)/2. This is greater than deg h=m-1, so the primitive q^2 orbit is impossible as well. Statement C follows.

## 5. Verification, limits, and handoff

Exact local Python 3.13.5 checker (dependency-free finite-field polynomial gcd, independent direct coefficient convolution) passed:
- 5397 prime-order and 3003 prime-power order gcd checks, including 518 edge checks and zero harmonic positive gcds in this finite scope;
- q<=79, q=3 mod4, q>=7, q^a<=343, p<=397, p!=q, order exactly phi(q^a)/2, all m from f+1 through min(d,p-1);
- 217 prime-square lower-order checks with p>q and 32 strict degree-bound-eligible complete nonsingularity controls (additional complete gcd checks run whenever the non-Teichmuller condition holds);
- 2115 direct convolution/partial-fraction comparisons, and a positive synthetic nonharmonic example verifying the reciprocal orbit mechanism at q=7,p=11.
Runtime 11.75 s, peak RSS 96140 KiB. Finite checks do not establish the general result; the algebraic proof above is independent. The no-positive result in the unchecked edge bands is not a universal claim. Test script: python3 Yamamura/Research/check_half_orbit_reciprocal.py.

Lean/lake/elan absent; git ls-remote failed DNS resolution. Pinned cache, repository tests, Lean and scripts/verify.py NOT RUN. The accompanying Lean field identity is a candidate only; first formal goal is checking it, then reciprocal divisibility using Frobenius and the partial-fraction identity. Next commands:
    lake exe cache get
    lake env lean Yamamura/Research/HalfOrbitReciprocal.lean
    python3 Yamamura/Research/check_half_orbit_reciprocal.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining mathematical obstacle: even if the compressed resultant is a unit, its quadratic character may be +1. Split primes and smaller odd orbit orders remain possible; there is no proof of a negative character for every odd square. The next pointwise step is to control the quadratic character over the two maximal odd orbit factors, or find an odd valuation elsewhere. No final result or graph promotion.
