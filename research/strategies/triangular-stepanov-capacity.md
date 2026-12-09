# Triangular Stepanov capacity for actual harmonic norm collisions

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550566975), #202/#248/#253/#266/#279/#283/#354/#368/#372/#378/#384/#387/#388/#391/#392/#395/#396/#397/#415/#419. Primary role: mathematical research. Reviewed the requested PR descriptions, #396/#397 full strategies, #248/#407 failure notes (returned portions), #253/#279 full strategies, and latest titles through #425. Not a full patch audit. Credit #266/#279 for the underlying Stepanov derivation and Hermite jet proof. The new mathematical delta is a triangular rather than rectangular monomial budget, improving the leading constant, and its application to nonexact leading bands via power-image fibers. No priority claim on the shared underlying method.

## 1. Stronger geometric capacity

Let p>m>=4 be a prime characteristic and K an algebraic closure of F_p. Let f(X)=c+sum_{i=1}^m X^i/i, c in K. Let S consist of k distinct pairs (u,v) in K^2, v nonzero. Count distinct x !=0,1 for which (f(x),x^m) is in S. If integers A,C,D,T satisfy A,C,D>0, T>=C-1, AC<=m, D<=p and

    A*(C*(T+1)-C*(C-1)/2) > k*(AD+D(D-1)/2),                (1)

then their number is at most floor((A-1+m*T)/D).

Proof. Use unknown coefficients of Psi(X,Z,Y) supported on 0<=a<A, 0<=c'<C, 0<=b<=T-c', in monomials X^a Z^b Y^c'. This triangular region has exactly the left-hand number of (1) unknowns. The rectangular choice in #279 includes high total b+c' monomials, raising the final degree. Substitution psi(X)=Psi(X,X^m,f(X)) is injective on the triangular space: take the least b with nonzero coefficient g(X,Y) and reduce after dividing by X^(mb) modulo X^m. The change X=1-exp(-t) in truncated power series sends f to c+t modulo t^m. After triangular basis changes the AC functions t^j exp(-i t), i<A,j<C, are independent modulo t^(AC), because their derivative-jet matrix is the transpose of Hermite evaluation at the distinct points -i on polynomials of degree <AC. The ideals (Z+i)^C are pairwise coprime, and factorials up to m-1 are units since p>m. Thus g(X,f(X)) cannot vanish modulo X^m. This is the #279 jet argument, unchanged.

Let L=X(1-X) partial_X + m(1-X) Z partial_Z + X(1-Z) partial_Y. Substitution intertwines L with X(1-X)d/dX, because (1-X)f'=1-X^m. Impose (L^j Psi)(X,v,u)=0 as a polynomial in X for every pair in S and j<D. Each iteration raises X-degree by at most one, so the number of homogeneous linear conditions is at most the right side of (1). A nonzero solution exists, and its substitution is nonzero by injectivity. At each counted root all these Euler derivatives vanish; since x(1-x) is nonzero, the ordinary derivatives up to D-1 vanish by triangularity. Since D<=p, their factorials are units, giving multiplicity at least D. Every original monomial has substituted degree a+m(b+c')<=A-1+mT, proving the bound. This works over the algebraic closure, even when the roots or fibers are nonsplit.

For 1<=k<=floor(sqrt(m)), set

    t=floor((4*k*m)^(1/3)), A=floor(t^2/(4*k)), C=t,
    D=2*A, T=floor(3*t/2)-1,
    K_tri(m,k)=floor((A-1+m*T)/D).

Here A>=1: for k=1,2,3 check t>=2,3,4 respectively, and for k>=4 use t>=k. AC<=m and D<=m since t>=2; T>=C-1. The triangular count divided by A is t*floor(3t/2)-t(t-1)/2>=t^2, whereas the constraints equal k(4A^2-A)<At^2. Thus (1) holds. Uniformly in this k range,

    K_tri(m,k) <= (3/2^(2/3)+o(1)) (km)^(2/3).

Indeed t=(4km)^(1/3)+O(1), A=t^2/(4k)+O(1) has uniformly vanishing relative rounding error, and T=3t/2+O(1). The leading constant 1.88988... improves #279's 3/2^(1/3)=2.38110... by a factor 2^(-1/3). For finite inputs take the minimum with all prior exact bounds; rounding need not improve every small input. The continuous triangular optimization gives a+d/2+1/(2ad) at A~a*m^(2/3),D~d*m^(2/3), minimized at d=2a and a=2^(-2/3). This is an improvement of the construction, not an optimality claim for the mathematical problem.

For all m-1 nonidentity mth roots, apply to the k largest distinct critical-value fibers with v=1. The number of distinct values is at least (2/(3*sqrt(3))+o(1))*sqrt(m), improving the displayed #279 constant sqrt(2)/(3*sqrt(3)); the collision-pair order O(m^(3/2)) remains.

## 2. Actual above-degree support and global cancellation

For odd n let L_n=lcm(1,...,n), A_n=L_n F_n, R_d=Res(Phi_d,A_n) for d>1 dividing n. For p>n, L_n is a unit and the nth roots are separable. Let a_d be the number of distinct common irreducible factors of Phi_d and F_n mod p. Then

    sum_(d|n,d>1) a_d ord_d(p)
       = deg gcd(F_n,(X^n-1)/(X-1)) <= K_tri(n,1).

No assumption about norm valuation depth. This applies to the actual R_d, not arbitrary surrogate values. In particular an actual odd-valuation row S_p={d:v_p(R_d) odd} has even cardinality under global squareness and satisfies sum_(d in S_p) ord_d(p)<=K_tri(n,1); each such order is odd. Intersect with #253's lifting budgets, #395's feasible even-clique rows, and the actual Smith tensor collision budgets of #397/#415. Every possible row with sum above the new bound is excluded before cut optimization. If an actual odd valuation at a conductor d cannot fit any even row under the combined capacities, p itself witnesses nonsquareness. This is stronger than the same sufficient test using #279's larger capacity whenever a candidate row is removed. It does not force an odd valuation to occur.

Strict hard-quarter control: q=1607,r=3259,s=5237213,n=27428400007369,k_dyadic=44,p=246948369381773. All three primes are below 2^64 and checked by SymPy's deterministic primality routine. Here B=ord_(qr)(p)=1308087, J=1607, ord_n(p)=2102095809 is odd, and (J+1)*ord_n(p)=3380170060872<=n. #279's K(n,1)=2165589964 allows this orbit, but K_tri(n,1)=1718834687 excludes it. Thus p cannot divide the actual R_n, even though the older displayed Stepanov and relative-degree caps permit it. This is a new strict support exclusion, NOT a new nonsquare-degree proof. No huge integer resultant was evaluated.

## 3. Nonexact leading bands and the #396 wild correction

Let p<=n be odd, e=floor(log_p n), a=v_p(n), r=n/p^a, m=floor(n/p^e). The actual p-integral A=p^e F_n reduces to H_m(X)^(p^e), where H_m(X)=sum_{i=1}^m X^i/i and m<p. A scalar unit from L_n/p^e has no effect on root support. For nonidentity tame roots alpha of order d|r, put t_d=d/gcd(d,m). Every alpha^m has exact order t_d. For a collection of selected distinct tame conductors, choose S={(0,v):v primitive t_d root for some selected d}; repeated image orders counted once. Its size k is sum of phi(t) over distinct t. More sharply one may select only specified Frobenius image orbits, using the union of their actual image roots. If m>=4 and k<=sqrt(m), the sum of degrees of all distinct singular tame orbits with these image constraints is at most K_tri(m,k). This follows directly from Section 1 applied to H_m (constant zero) and holds for nonexact bands without m|n or n=m*p^e. For larger k or small m use the ordinary degree bound m-1 on nonzero roots. For d|m the image size is one, irrespective of the size of n or r.

At nonidentity tame orbit O, #396's paper-level exact formula says that an odd wild contribution needs c_O>T_j with T_j>=e-a+2>=2. The tame contribution also vanishes if c_O=0. Therefore all nonidentity tame origins of odd rows, including all wild shells, must lie in the singular union just bounded. Count the same tame orbit only once even if it contributes to several wild shells; #396 determines which shells and their parity, #397 uses the resulting actual Smith profiles. The identity orbit is separate. The geometric bound itself does not rely on the unformalized local valuation formula. No claim that the leading-root budget controls arbitrary p-adic depths.

Strict nonexact-band control: n=(5*1019)^2=25959025,p=25453,e=1,m=1019,remainder=22418, d=1019. Here ord_d(p)=509 is odd and within the old degree bound m-1, but exceeds K_tri(m,1)=191. Since d|m all image roots equal 1. Thus the actual R_d is a p-unit, even though the band is not exact. Independent full finite-field gcd of H_m and Phi_1019 is 1. This extends the capacity to a class of bands not treated by the exact-band section of #279; the older general geometric theorem could also be specialized to this projection, with a weaker displayed constant. This is support exclusion, not an asserted odd discriminant valuation.

## 4. Separate concrete discriminant witness

The s=85293 case mentioned in #417 is certified independently of the triangular exclusion: n=7274895849 is hard (dyadic k=32), p=2424965351 is prime, p^2>n, 2p<=n<3p. For exponent-one Band 2 the actual leading factor is H_2(X)=X(X+2)/2, and the monomial/scalar norm is a square since n-1 is even. Hence the local unit character of the true discriminant is that of G_n(-2)=(2^n+1)/3. Exact residue 1557004011 has Euler power -1 modulo p. This gives an actual nonsquare discriminant for this individual degree. No claim that this is new relative to all concurrent computations, or that it follows from the new capacity; this is a separate check beyond #399's root 61304 frontier.

## 5. Verification and remaining obligation

Local Python 3.13.5/SymPy 1.14.0 checker passed all parameter cells 4<=m<=1000,1<=k<=floor(sqrt(m)); five explicit finite-field auxiliary nullspaces, substitution nonvanishing, degree and gcd multiplicity checks; the strict large-order exclusion, independent nonexact-band full gcd and the concrete Band-2 witness. No full huge integer norms computed. Mathematical proof is separate from the finite checks.

Lean 4.36.0 now compiles `Yamamura.Research.TriangularStepanovBudget`: kernel-checked triangular budget arithmetic plus exact strict above-degree dimensions, nonexact-band dimensions, independent Band-2 square, and replay dimensions. Hermite jets, triangular finite-field support, differential intertwining, power-image projection, resultant/norm bridge, and concrete unit-character bridge remain unformalized. Local verification: PASS exact Python/SymPy checker (all parameter cells, five auxiliary systems, strict large-order exclusion, full nonexact-band gcd, concrete Band-2 residue); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md. First remaining formal goal: formalize Hermite jets, triangular support, differential intertwining and the power-image projection. Replay:
    python3 Yamamura/Research/check_triangular_stepanov.py
    lake exe cache get
    lake env lean Yamamura/Research/TriangularStepanovBudget.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First remaining mathematical goal: prove that for EACH prescribed residual hard degree a prime has an odd actual total valuation or negative normalized unit. The improved capacity excludes additional actual support possibilities and tightens the cancellation feasible set, but permits all-even profiles and pairs of completely split roots. It supplies no uniform upper bound on the total eligible prime mass and no universal witness existence. No GRH, no density-to-pointwise inference, no complete proof, no formal/linked promotion. Fixed Target/Result/graph/STATUS/route/workflow/verifier unchanged.

## Lean verification status

`Yamamura.Research.TriangularStepanov` now compiles under Lean 4.36 and is kernel-checked: triangular dimension-budget inequality `k(4A²−A) < A·U` from the capacity hypotheses, strict above-degree exclusion dimensions, nonexact-band comparisons. Registered as graph node `triangular-stepanov-input`. Hermite jets, triangular support, power-image projection, and actual-norm bridges remain unformalized.
