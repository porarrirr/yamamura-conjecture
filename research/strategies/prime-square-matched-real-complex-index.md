# Matched real/complex cubic collision ideals at the actual prime-square degree

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7548377765), #235/#253/#283/#301/#305/#307/#308/#311/#312/#318/#322/#325/#328/#337/#339/#340/#341/#345/#346/#348/#352/#353. Primary role: mathematical research. Credit #275 for cubic normalization, #340 for exact nonsplit content, #341 for real critical products and aggregate intersection. Candidate prose theorem; no universal nonsquareness claim.

## 1. Actual matched index

Let q be an odd prime, n=q², L=lcm(1,...,n), A(X)=L(1+sum_(j=1)^n X^j/j), U=Res(Phi_q,A), V=Res(Phi_(q²),A). These are the actual positive nonzero norms. Write K=Q(w) for w primitive of order q², K+=Q(w+w^(-1)), O its ring of integers. For each a in (Z/qZ)^*/{±1} choose a representative and put z=w^(qa). Put B(t+t^(-1))=A(t)A(t^(-1)), the integral symmetric Laurent expression of #341.

For any two distinct nonidentity nth roots define
    delta(t,s)=(A(t)-A(s))/(t-s)^3.
For a lower/upper real pair put
    gamma_a=(B(w+w^-1)-B(z+z^-1))/((w+w^-1)-(z+z^-1))^3,
    E_a=product_(eps,eta in {±1}) delta(w^eps,z^eta).
Both gamma_a and E_a belong to O and are nonzero. Indeed A'=L(1-X^n)/(1-X) vanishes at the critical roots; expanding at s gives A(s+T)-A(s)=T²Q(T) with integral coefficients and 2Q(t-s)=-(t-s)Q'(t-s). Hence 2delta is integral, and the denominator is a unit at 2 by injective reduction of odd-order roots. The same argument applies to B since B' vanishes at the real coordinates (#341). Nonvanishing follows from strict monotonicity of Re F at distinct real coordinates (#270/#341); different conductors cannot have the same coordinate, even after inversion. E_a is invariant under simultaneous inversion, so lies in K+. Changing the representative a to -a leaves both quantities unchanged.

Define
    I_a=(gamma_a,E_a) in O,
    T_q = prime-to-q part of product_a N_(K+/Q)(I_a).
Here the norm is the positive ideal index, and the sum ideal takes the MINIMUM of the two ideal valuations. This is an actual fixed-target integer, not an auxiliary polynomial norm.

## 2. Theorem: simultaneous orbit-matched refinement

Let J be the ordinary complex cubic cross-index (product of delta over all lower and upper critical roots), and K_q the real cubic index of #341 after removing forced band-one content M_n^((q-1)q(q-1)/4). Then

    T_q | gcd(|J|, K_q).

Proof: the conjugates of gamma_a, over K+ and all a, enumerate each real lower/upper pair once. The conjugates of E_a enumerate each such pair with all four complex orientations, hence their product equals J, up to irrelevant sign. The norm of I_a divides each principal ideal norm. At primes p dividing the stripped M_n, p!=q, A mod p is a unit scalar times X^(p^k). On distinct nth roots this monomial has distinct values, since p is coprime to n. Therefore every delta and E_a is a p-unit (denominators are units), and T_q has no such prime. This gives divisibility by the stripped real index as well.

For every prime p!=q set f=f_q^+(p), g=f_(q²)^+(p), the least exponent giving ±1 modulo the respective conductor. Then

    v_p(T_q) >= min(g v_p(U), f v_p(V)).                    (1)

Proof: work in an unramified splitting field at p, with v(p)=1. For one real pair set a,b to the valuations of A(w),A(w^-1), and c,d to those of A(z),A(z^-1). All are nonnegative integers. Denominators are units, so v(gamma)>=min(a+b,c+d) and v(E)>=sum_(i in {a,b},j in {c,d}) min(i,j)>=min(a+b,c+d). The last elementary inequality follows from sum_j min(i,j)>=min(i,c+d), then summing over i. Consequently v(I_a) at this embedding is at least min(v(B(w+w^-1)),v(B(z+z^-1))). Summing over all real pairs gives the ideal norm valuation; each Frobenius orbit contributes f or g identical values, respectively. The same elementary sum-min inequality as #341 gives (1). For p=2 the argument still holds because n is odd.

If UV is square, write U=D u²,V=D v² with D squarefree positive. By the upper lift filter and residue-degree divisibility (#253/#305), every p|D has B_p=ord_q(p)=ord_(q²)(p) odd, hence f=g=B_p. Both norm valuations are positive multiples of B_p. In particular

    product_(p|D) p^(B_p²) | T_q.                           (2)

The full bound is (1); (2) is its squarefree-kernel consequence. Combining with #340, for any nonsplit p|D choose an odd prime ell|B_p; p divides both actual coefficient contents C_(q,ell),C_(q²,ell). Thus D_ns divides gcd(T_q,G_q) with G_q as in #340. All split common odd primes divide T_q. This refinement preserves the stronger residue-degree weighting already implicit in #341's valuation bound; the new part is the smaller integer T_q, with no loss of that bound.

Under the hypotheses of #301 (RH, Dirichlet GRH, D>1), the required large common mass must be supported by this smaller integer, not by the aggregate gcd. A uniform log T_q < c q for c<0.292162488880... would suffice eventually, but is NOT proved. No claim of universal nonsquareness, of D=1 exclusion, or of a new solved degree.

## 3. Exact fixed-constant algebra inside a matched orbit

For raw critical values x=A(w), u=A(w^-1), y=A(z), v=A(z^-1) put B1=xu, B2=yv, S1=x+u, S2=y+v. The four-difference numerator E satisfies the polynomial identity

    E=(x-y)(x-v)(u-y)(u-v)
      =(B1-B2)^2+(S1-S2)(S1 B2-S2 B1).

This is the resultant of two monic quadratics with these sums and products. At an unramified prime p, a matched collision with B1=B2 mod p is therefore either a genuine simultaneous zero of the real products (B1=B2=0 mod p), or S1=S2 mod p (the unordered pair of actual critical values agrees). If S1!=S2 and the matched collision occurs then both actual norms are divisible by p. Conversely, actual simultaneous zeros of the real products always give a matched collision. These are statements about divisibility, not odd valuations. This separates the remaining nonzero false positives into a much more specific simultaneous trace/product collision; it uses the actual A with constant 1. The exact sum/product identities and all-depth bound hold without assuming generic root simplicity.

## 4. Strict actual evidence

At completely split p>q², denominators and L are p-units. Direct Horner evaluation of 1+sum X^j/j at every nth root gives counts of complex equal pairs, real equal product pairs, and real pairs having BOTH a product equality and at least one of the four complex equalities:

| q | p | primitive root of order q² | complex | real | matched |
|---:|---:|---:|---:|---:|---:|
| 11 | 30493 | 30009 | 1 | 1 | 0 |
| 17 | 6359 | 6222 | 1 | 1 | 0 |
| 29 | 10093 | 4096 | 4 | 1 | 0 |
| 29 | 33641 | 9880 | 1 | 1 | 0 |

All these p divide both aggregate indices but not T_q. The two q=29 rows are in the hard quarter and p=33641>q³. There are no critical zeros in either block in these controls. Credit #341 for its individual index counts at q=29; the matched count and resulting prime exclusion are the delta. These are false-positive eliminations, not actual odd/odd cancellation examples or new degree coverage. The q=11,17 rows are independent non-hard controls. Additional #341 single-index controls are reproduced.

Local Python exact replay PASS: 8 actual rows, 20,736 sum-min cells and 2,401 integer algebra cells. Checker is transcribed from executed code; clean checkout not run. Lean/lake/elan unavailable. Standalone Lean candidate covers only elementary algebra, not the ideal and cyclotomic bridges. Lean 4.36, cache, repository tests and verifier NOT RUN. No Target/Result/graph/route/STATUS/verifier changes or formal promotion.

## 5. Remaining obligations and handoff

First formal goal: compile PrimeSquareMatchedIndex.lean, then establish ideal sum valuation, norm enumeration and cubic integrality. First mathematical goal: bound the actual residual prime-to-q matched ideal norm, especially trace/product collisions and true common split roots, at the O(q) log scale, or find a private odd valuation. The D=1 branch and the q-adic height gap (#311/#322/#325) remain separate. No reliance on extending small-prime search or reoptimizing the #310/#312 test function.

Replay:
    python3 Yamamura/Research/check_prime_square_matched_index.py
    lake exe cache get
    lake env lean Yamamura/Research/PrimeSquareMatchedIndex.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
