# Joint cyclotomic fiber capacity and unramified content descent

Refs #1 (target/exploration), #69/#76/#151/#202/#227/#231/#247 and concurrent #251.
Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542157747.
Primary role: mathematical research. Prose proof candidate; no formal or linked graph promotion.
The new parts are the stronger joint budget using the constant row, the all-depth
coefficient-content formula, and the small-prime joint capacity. The simultaneous
large-prime budget itself overlaps concurrent #251 and is credited.

## Setup

Let n>1 be odd, A=lcm(1,...,n) F_n, R_d=Res(Phi_d,A) for 1<d|n.
The known nonvanishing and conjugate pairing give positive R_d.
For odd square n the discriminant has the same rational squareclass as
P_n=product_{1<d|n} R_d (see #151/#227).
Fix an odd prime p. For each d prime to p put
b_d=ord_rad(d)(p), c_d=gcd(d,p^b_d-1), J_d=d/c_d, f_d=ord_d(p).
Odd-prime LTE proves ord_c_d(p)=b_d, f_d=b_d J_d and, for L|J_d,
ord_(d/L)(p)=f_d/L. Also rad(c_d)=rad(d) and J_d is odd.

## 1. Exact all-depth descent, p not dividing d

For d>1 put c=c_d, J=J_d, b=b_d and write
A(X)=sum_{r=0}^{J-1} X^r B_r(X^J), B_r in Z[X].
Let O=Z_p[Y]/Phi_c(Y). It is a product of unramified integer rings O_i
of residue degree b, since p does not divide c. Denote by y_i the image
of Y in each factor. The polynomial X^J-y_i is irreducible modulo p:
any root has exact order d (rad(c)=rad(d), and c contains every prime
factor of J), hence has degree J over the residue field of y_i by the
order formula. This also shows that O_i[X]/(X^J-y_i) is the integer
ring of the unramified extension of relative degree J, with the
displayed powers of X an integral basis reducing to a field basis.

Define k_i=min_r v_p(B_r(y_i)), with v_p(0)=infinity. Each k_i is finite:
otherwise A would vanish at a primitive d-th root in characteristic zero.
For z satisfying z^J=y_i the coefficient basis gives
v_p(A(z))=k_i, since after dividing all coefficients by p^k_i at least
one coefficient reduces nontrivially and the basis is independent.
All J roots above y_i give this same valuation.

Let I=(B_0(Y),...,B_(J-1)(Y)) in O. Then I O_i=p^k_i O_i, and
length_Zp(O/I)=sum_i b*k_i. Consequently

    v_p(R_d)=J*length_Zp(O/I)=J*sum_i b*k_i.                 (1)

This is an exact integer valuation, not a mod-p support bound, and
requires no p>n assumption or bound on singularity depth. It also works
for arbitrary integral A nonvanishing at the primitive roots and p|n
provided p does not divide d. In particular it eliminates the large
extension from the valuation problem; for odd n, J odd, parity is
exactly the parity of the smaller coefficient-ideal length.
The normalized unit is also exact:
write C_i(X)=sum_r (B_r(y_i)/p^k_i mod p) X^r in F_(p^b)[X]. Then

    (R_d/p^v_p(R_d)) mod p
      = product_i N_(F_(p^b)/F_p)(Res_X(X^J-ybar_i,C_i(X))). (2)

Indeed the relative norms of the scaled element are units; reduction
commutes with the integral multiplication determinant, and the outer
norm is the residue-field norm. This formula is not a claim of
independence between different d. It gives an exact local transfer
once the coefficient contents are known, including high-depth
singularities. In comparison with #247, (1) computes valuations by a
coefficient ideal in the smaller base, without constructing a relative
norm polynomial or a determinant of rank J. The determinant is still
needed for the unit (2). The identity
Phi_d(X)=Phi_c(X^J) and resultant composition give an independent
check of the outer norm construction.

## 2. Joint large-prime collision budget

Suppose p>n, and let L|n. For every d with L|J_d, let a_d be the
number of distinct Frobenius orbits of primitive d-th roots at
which A vanishes modulo p. We claim simultaneously

    (L+1) * sum_{d>1, L|J_d} f_d*a_d <= n.                 (3)

Proof: n=LM. When a primitive d-th root z is singular, y=z^L has
exact order d/L>1 (rad(d/L)=rad(d)). The orbit of z over F_p(y)
has length L; hence its full L-th-root fiber is singular.
Different d have different projected exact order d/L. Each
original Frobenius orbit projects to f_d/L distinct y, and two
different orbits of the same order cannot project to the same y,
because the entire fiber is already contained in one orbit.

For completeness the full-fiber multiplicity of #76 is recalled
here, with its constant row retained; this is stronger than
using only the nonzero rows. In F_p[Y,Y^-1] set

    B = c0*Y^-1 + sum_{h=0}^{M-1} Y^h/prod_{r=1}^L(Lh+r),
    c0 = 1/prod_{r=1}^{L-1}(r-L),
    E=L Y d/dY, P(T)=prod_{r=1}^L(T+r), P_r=P/(T+r).

The normalized F_n (p-unit normalization) vanishes on the whole
fiber exactly when every P_r(E) B vanishes at y: grouping its
terms by residue modulo L gives the coefficient rows, including
Y^-1 in the last row for the constant 1. The P_r are a basis
of polynomials of degree <L by evaluation at -r. Also P(E)B=G_M
with G_M=1+Y+...+Y^(M-1). Therefore E^j B(y)=0 for j=0,...,L-1;
since G_M(y)=0, the monic differential identity forces E^L B(y)=0
as well. Applying E once more gives E^(L+1) B(y)=E G_M(y)!=0,
because y!=1 is a simple root of G_M. The Euler derivatives and
ordinary derivatives are triangularly equivalent at y!=0; p>n
ensures L and all relevant factorials are invertible. Thus the
degree-M polynomial YB has multiplicity exactly L+1 at every
projected root. Its degree gives
(L+1)*sum f_d*a_d/L <= M, proving (3). If M=1 there are no
projected nonidentity roots and the claim is empty.

In particular if p divides R_d and R_e for two distinct orders
with L|gcd(J_d,J_e), then (L+1)(f_d+f_e)<=n.
The full constant row makes (3) at least as strong as the
nonconstant-row bound in concurrent #251 for nonempty fibers
(in the range n>=L(L+1)); individual #76 bounds are recovered.
It is a genuine joint restriction: the two individual bounds
alone do not imply it.

Strict arithmetic example in the hard dyadic quarter:
n=161^2=25921, p=25939 (prime), orders d=3703=7*23^2
and e=25921. Both have b=33, J=23 and f=759 (odd).
Their c values are 161 and 1127. Individually
24*759=18216<=25921, yet jointly 24*1518=36432>25921.
Thus these two actual norm factors cannot both be divisible by p.
This is a strict exclusion relative to the individual #76 bounds,
not a claim that either factor is actually divisible by p. Other
orders remain possible, so this does not establish nonsquareness
at n=25921.

## 3. Joint small-prime capacity, p<=n

Suppose p<=n and p does not divide n (the same proof applies
to the tame-index factors if p|n). Write m=floor(n/p^e),
e=floor(log_p n). A mod p is a nonzero scalar times H_m(X)^(p^e),
where H_m=sum_{i=1}^m X^i/i and m<p. For L|J_d, the same
full-fiber argument gives a collection of disjoint projected
roots. If m<L none can exist. If m>=L, group the harmonic
polynomial by residue modulo L. Its last row is
sum_{h=0}^{floor(m/L)-1} Y^h/(L(h+1)), nonzero of degree
floor(m/L)-1. Every full-fiber zero must be a root of this row.
Consequently simultaneously

    sum_{d>1, L|J_d, p not dividing d} f_d*a_d
          <= L*(floor(m/L)-1)                              (4)

when m>=L; the sum is zero otherwise. This uses no
squarefreeness hypothesis on H_m, only distinct projected
roots. It supplements the individual incomplete-block bounds;
no claim that it dominates every individual bound.

## 4. Global square hypothesis and limitations

If P_n is square and v_p(R_d) is odd, some different R_e has
odd valuation. For p not dividing d or e, both residue degrees
are odd (by (1)); a common divisor L of their defects must
satisfy (3) or (4). These inequalities remove prohibited
cancellation partners before computing any p-adic digits.
If all possible odd partners are excluded (including by
known nonsingularity or by the even-degree norm parity),
the odd valuation of R_d certifies the full discriminant.
For p|n the wild factors must also be accounted for; (4)
only restricts the tame-index factors and does not alone
exclude cancellation by wild factors.

The remaining mathematical obstacle is to produce for every
hard-quarter square n a prime and a nonzero odd total valuation
or nonresidue unit. Neither (1) nor the capacity inequalities
provide that existence, and at split primes L=1 the capacity
is weak. No improvement to the exceptional-set bound of #228,
no GRH use, no new finite coverage, and no complete proof or
refutation are claimed.

## Verification and handoff

Python 3.13.5 / SymPy 1.14.0 exact standalone checker run locally:
strict order/inequality certificate; six exact actual small norm
valuation and p-free unit comparisons (all valuation zero);
three synthetic positive-depth tests with depths 1,2,3 in one
fiber, actual norm valuations 5,10,15; four nontrivial exact
resultant composition checks. Synthetic examples are explicitly
not truncated-log evidence. Lean 4.36.0 now contains
`Yamamura.Research.JointCyclotomicFiberCapacity`: kernel-reduced exact hard-quarter joint obstruction, order/prime comparisons, synthetic-depth rows, and replay dimensions. The residue power-basis content identity, unramified ideal-length and norm valuation identities, disjoint projected Frobenius orbits, incomplete-block multiplicity budget, and resultant-composition bridges remain unformalized. Local verification: PASS exact Python/SymPy checker; PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). Draft candidate.
First remaining formal goal: prove the residue power-basis content identity
in an unramified extension, then ideal length and norm valuation.
For (3), formalize joint disjointness of projected Frobenius orbits
and the #76 multiplicity budget. For (4) use the last coefficient row.

Replay:
    python3 Yamamura/Research/check_joint_cyclotomic_fiber_capacity.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target, Result, proof graph, active route, or verifier changes.
