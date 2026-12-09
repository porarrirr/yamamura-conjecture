# Global compound-product filter for actual full-fibre collision primes

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550783131), #253/#254/#395/#396/#397/#402/#420/#421/#426. Primary role: mathematical research. Main AGENTS.md, STATUS.md, Target, proof graph, literature and failure index read; main strategy/failure directories contain only their README files. Relevant PR descriptions and exact #396/#397/#426 notes read; latest listing through #429 and concurrent divisor-adaptive Stepanov result found. Credit #253/#254 for full-fibre compression and #426 for the one-dimensional residual-product restriction. This note extends that restriction to every residual degree, strengthens its root-of-unity subgroup to the image of a power map, and gives a fixed-degree global integer filter for above-degree common-support primes. It does not dominate exact gcd or Stepanov capacity algorithms, and it does not prove universal selection.

## 1. Actual full fibres and the compound-product constraint

Fix odd n>1, odd J|n, M=n/J>=3, prime p>n. Put
```
P(Y)=1+sum_(h=1)^M Y^h/(J binom(Jh,J)),
K=J binom(n,J),
G_M=1+Y+...+Y^(M-1).
```
Let B be the monic squarefree polynomial encoding ANY Frobenius-stable collection of nonidentity Mth roots y for which every x with x^J=y is a zero of the actual F_n modulo p. Write b=deg B, k=(J+1)b, r=M-k, g=gcd(M,p-1), g'=g/gcd(g,J+1). Then

* B^(J+1) divides P mod p, hence k<=M.
* Some monic divisor of KP mod p of degree k has constant term in the subgroup of F_p^* of order g'. In fact B^(J+1) is such a divisor.
* Equivalently some monic degree-r divisor T of KP has T(0)/K in that subgroup.
* Thus let V_i be the set of constant terms of degree-i monic divisors of KP modulo p (multiplicities included). The simultaneous support bound improves to
  b <= max{t>=0:(J+1)t<=M and V_((J+1)t) intersects mu_(g')}.
  Every admissible b must itself be in this set; gaps are also excluded, rather than merely lowering its maximum.

Proof of the multiplicity, recalled for self-containedness: group actual harmonic coefficients into J Laurent residue polynomials B_a(Y), a=1..J, with B_a=sum_(h=0)^(M-1)Y^h/(Jh+a) plus Y^(-1) when a=J. At a full fibre their values vanish because a polynomial of degree <J vanishes on J distinct roots. Write D0=JY d/dY and S=G_M. Then (D0+a)B_a=S. Iterating, D0^t B_a=(-a)^t B_a+sum_(i=0)^(t-1)(-a)^(t-1-i)D0^i S. The alternating binomial combination C=sum_a(-1)^(a-1)binom(J-1,a-1)B_a equals P/Y by the partial-fraction identity for consecutive linear factors. For t<=J, every term involving a polynomial in a of degree <J-1 cancels; the only possible surviving term contains S(y)=0. Hence D0^t C(y)=0 for t<=J. Triangular conversion to ordinary derivatives is valid since p>n and y!=0. This proves the claimed multiplicity.

For the new constraint, let u be the product of the roots of B. Frobenius stability gives u in F_p^*, and u^M=1 because every root is an Mth root of unity. Thus u^g=1. Since J+1 is even, the constant coefficient of B^(J+1) is u^(J+1), whose order divides g'=g/gcd(g,J+1). The complementary monic divisor has constant K/u^(J+1), because KP is monic with constant K. This proves all the assertions, including the power-image restriction even when r=1. The divisor-constant sets V_i can be computed by multiplying constants of irreducible factors with their permitted multiplicities and retaining total degrees; no assumption that the factorization is squarefree is used.

For selected actual singular conductor orbits with J dividing their lifting defects as in #253/#254, projection to full J-root fibres divides the disjoint root count by J. The result applies to their union and thus to the joint capacity in #395. This is an arithmetic restriction on actual possible support, not an arbitrary model of independent norm columns.

## 2. Nonzero fixed-degree global integer certificates

Take a positive integer D clearing denominators of the coefficients of KP, so that its prime factors are <=n. Let C be the companion matrix of the monic rational polynomial KP and let W_k be the matrix of the kth exterior power of D C, in the natural exterior basis. It has integer entries. For 1<=b<=floor(M/(J+1)), k=(J+1)b, put
```
h*=M/gcd(M,J+1),
E_(n,J,b,h)=abs det(W_k^h - D^(kh) I),    h|h*,
E_(n,J,b)=E_(n,J,b,h*).
```
Every one of these integers is NONZERO. Indeed all complex roots of P have absolute value strictly greater than one. To see this, write P=sum a_i Y^i with a_0>=a_1>=...>=a_M>0 and a_(M-1)>a_M (true for M>=3). If P(z)=0, then a_0=sum_(i=1)^M(a_(i-1)-a_i)z^i+a_M z^(M+1). For |z|<1 this contradicts the triangle inequality. For |z|=1 equality forces z^M=z^(M+1)=1 because both coefficients are positive, hence z=1, impossible as P(1)>0. The eigenvalues of W_k are D^k times products of k roots with multiplicity, by triangularizing C and taking exterior powers. They all have absolute value strictly greater than D^k. Thus none of their hth powers equals D^(kh).

If an actual nonempty fibre collection has degree b at p>n, then p divides E_(n,J,b,g') and hence E_(n,J,b). In characteristic p, D is a unit; choose the k roots with multiplicity corresponding to B^(J+1) from the roots of KP. Their product is u^(J+1) (sign + as k is even) and its g'th power is 1. This gives an eigenvalue of W_k mod p with the required power, and forces the determinant to vanish mod p. The divisibility of g' into h* follows prime-exponent-wise from g|M: max(0,v_l(g)-v_l(J+1))<=max(0,v_l(M)-v_l(J+1)). Integer matrix factorization of X^(h*)-D^(kh*) by X^(g')-D^(kg') gives the integer divisibility. This supplies nonzero fixed-degree certificates for EVERY possible fibre count, not just the saturation case of #426. The exterior dimension binom(M,k)=binom(M,r) is smallest near saturation or very small k. No polynomial-time claim is made.

## 3. Direct global above-degree witness criterion

For an odd square n and L=lcm(1,...,n), use the actual positive norms R_d=Res(Phi_d,L F_n), d|n,d>1. The discriminant has squareclass of their product (derivative F'_n=G_n, the discriminant formula gives factor n and L^(1-n), both squares; sign positive for odd squares). Define the following fixed integer independent of the prospective witness prime:
```
Z_n=product_(2<=b<=floor(n/2)) E_(n,1,b).
```
For any cut S,T of the actual conductors, EVERY common prime p>n dividing both R_S=product_(d in S) R_d and R_T divides Z_n. Indeed p>n is unramified and L is a p-unit. Each block supplies at least one nonidentity n-th root of F_n mod p, with distinct orders across the two blocks. The union of their Frobenius orbits has b>=2 and satisfies the J=1 criterion. This is a global collision-only necessary divisibility, independent of any chosen p or prime distribution assumption.

Consequently take R_S, strip all primes <=n, and repeatedly divide by gcd with Z_n until the remaining U is coprime to Z_n (this deletes whole prime-power supports, not just one gcd). If U is not a square, some p>n has odd v_p(U)=v_p(R_S), and p cannot divide R_T. This gives an actual odd discriminant valuation. Equivalently, under global squareness every above-degree odd-support prime of each complementary block kernel is contained in the prime support of Z_n. One may intersect this filter with the actual #373 cross-tensor support and #397/#402 exact squareclass representatives, or use only the b certificates compatible with known orbit counts / cuts. The criterion is unconditional, no factoring of high complementary norms is required, but computing all E can be prohibitively expensive. It is not a claim that Z_n excludes all collisions, or that this filter dominates a complementary exact resultant or gcd. In particular, if U=1 or a square for every cut, this argument gives no witness.

## 4. Strict actual arithmetic and checks

Independent Python 3.13 / SymPy 1.14.0: 136 actual full-fibre gcd comparisons (4 nonempty), checking all possible orbit-degree unions; 6 exact characteristic-zero compound determinant controls (n=3,5,7, all b, h=1) and the applicable mod-p reductions. Actual hard degree n=25, p=751, J=1: old capacity 12, #426's single-residual-root test at most reduces it to 11, the new admissible b set is exactly {0,1}, and the actual full gcd has degree 1. Factor (degree, constant, multiplicity) data: (1,490,1),(1,671,2),(5,748,1),(17,468,1). Independent lifted critical root z=169055 mod 751^2 has F_25(z)=186999=249*751 mod 751^2. This confirms a known odd valuation with no new degree coverage. Also n=49,p=883,J=1 and n=441,p=883,J=7 have admissible set {0}; exact full-fibre gcds agree. Non-hard control n=75,J=5,p=337: g=3, g'=1; ordinary mu_g product test permits b=2, strengthened image test permits only b=0. This proves strictness relative to the coarser support relaxation (not dominance over exact gcd). No large global Z_n was computed. No new unresolved degree is claimed excluded.

Lean 4.36.0 now compiles `Yamamura.Research.ResidualCompoundCollisionFilter`, whose kernel-checked `image_power_bound` proves the elementary power-image core; added kernel-reduced exact strict subgroup dimensions, hard `n=25,p=751` control dimensions, and replay dimensions. Finite-field factor multiplicity, compound-eigenvalue/matrix bridge, actual harmonic full-fibre connection, and global private-nonsquare criterion remain unformalized. Local verification: PASS exact Python/SymPy checker (136 actual fibre gcd comparisons, six compound determinant controls, strict subgroup control, hard `n=25,p=751` Hensel control); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (18254 build jobs plus kernel replay and audit). Draft per AGENTS.md. First remaining formal goal: finite-field factor multiplicity and compound-eigenvalue bridge. First mathematical gap: prove that some actual low-block U is nonsquare uniformly for every survivor, or find another odd row / negative unit; all-even kernels and allowed large collisions remain. No proof-graph/STATUS/Target/Result/workflow/verifier changes.

Replay:
```
python3 Yamamura/Research/check_residual_product_capacity.py
lake exe cache get
lake env lean Yamamura/Research/ResidualCompoundCollisionFilter.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

## Lean verification status

`Yamamura.Research.ResidualCompoundCollisionFilter` now compiles under Lean 4.36 and is kernel-checked: power-image subgroup confinement `(a^h)^u = 1` for the strictly smaller subgroup — the compressed constant-term core. Registered as graph node `residual-compound-filter-input`. Finite cyclic subgroup and compound-matrix bridges remain unformalized.
