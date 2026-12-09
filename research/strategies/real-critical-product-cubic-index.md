# Maximal-real critical products and an independent cubic collision index

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7545836899), #66, #235, #251/#253, #262/#268/#270/#275, #283/#284, #288, #301/#305/#307/#308, #310–#313/#315/#318–#320/#322/#323/#325–#328, and concurrent #329–#338. Primary role: mathematical research. No universal nonsquareness or new degree frontier claimed.

The earlier complex cross-index measures equality of individual critical values. This note instead uses their conjugate PRODUCTS, in the maximal real cyclotomic fields, preserving every actual norm exactly. The resulting index is independent of the ordinary one, has one quarter as many cross pairs, admits a cubic normalization and removal of an entire leading-band-one prime product, and applies at the FIXED constant 1. It does not replace the fixed-target common-mass or D=1 obligations.

## 1. Strict order of the actual critical products

Let n>1 be odd, L=lcm(1,...,n), F=1+sum_{j=1}^n X^j/j, A=L F. For an nth root z, put x=z+z^{-1}. There is a unique polynomial B in Z[X] with
    B(z+z^{-1})=A(z)A(z^{-1})
as an identity in the Laurent variable z. Indeed the Laurent product is symmetric, and z^k+z^{-k} is an integral monic polynomial in x for k>=1, by the recurrence T_0=2,T_1=X,T_(k+1)=XT_k-T_(k-1).

**Theorem 1.** At the distinct real coordinates x of the nonidentity nth roots, B(x) is positive and strictly increasing in x. Consequently the values B(x) are pairwise distinct, and for each d|n,d>1 the number B(zeta_d+zeta_d^{-1}) generates Q(zeta_d+zeta_d^{-1}).

Proof. Credit #66/#270 for the integral interpolation. Set W(t)=1-t^n and f(z)=1+int_0^1 W(t) z/(1-tz) dt. At z^n=1 this equals F(z), by integrating the finite geometric sum. For nonidentity z on the unit circle write c=Re(z), so x=2c, and D_t=1-2tc+t^2>0. The real part of z/(1-tz) is (c-t)/D_t, strictly increasing in c: its derivative is (1-t^2)/D_t^2>0 for t<1. It is at least -1/(1+t); hence Re f(z)>=1-log 2>0.

Expand |f(z)|^2 into its constant, single-integral and double-integral terms. For the double-integral kernel use the exact identity
    Re[1/((1-tz)(1-u z^{-1}))]
    = (Re[1/(1-tz)] + Re[1/(1-u z^{-1})] - 1)/(1-tu).
Here Re[1/(1-tz)]=(1-tc)/D_t is nondecreasing in c, with derivative t(1-t^2)/D_t^2. The same holds for u. Thus the double-integral term is nondecreasing, and the single-integral term is strictly increasing, since W is positive on (0,1). All integrations are finite for c<1 (the exceptional corner t=u=1 has measure zero). This proves strict order. The conjugates of B(x_d) are indexed by the phi(d)/2 distinct real coordinates; injectivity gives the full field degree. This differs from the real-part monotonicity of the complex critical value used by #270.

Let phi_d^+(X)=prod_{z primitive of order d modulo inversion}(X-z-z^{-1}), the real cyclotomic polynomial. Define C_d(T)=prod_{phi_d^+(x)=0}(T-B(x)), a monic irreducible integral polynomial of degree phi(d)/2 by Theorem 1. Then
    R_d=Res(Phi_d,A)=prod_x B(x)=(-1)^(phi(d)/2) C_d(0).
In particular no auxiliary seed or replacement squareclass is used.

## 2. Real cubic index and weighted common support

**Theorem 2.** For distinct d,e>1 dividing n define
    J^+_(d,e) = prod_{x root of phi_d^+, y root of phi_e^+} (B(x)-B(y))/(x-y)^3.
Then J^+_(d,e) is a positive integer and
    Res(C_d,C_e) = Res(phi_d^+,phi_e^+)^3 J^+_(d,e).
For every prime p not dividing n, define f_d^+(p) as the least k>=1 with p^k=+1 or -1 modulo d. Then
    v_p(J^+_(d,e)) >= min(f_e^+(p) v_p(R_d), f_d^+(p) v_p(R_e)).
More precisely the left side dominates sum_{x,y} min(v_p(B(x)),v_p(B(y))) in an unramified splitting field.

Proof. First B'(x)=0 at all the nonidentity real coordinates. Differentiate the Laurent identity with respect to z. The right side has derivative zero at such z, because A'(z)=L(1-z^n)/(1-z) and A'(z^{-1})=0; the derivative of z+z^{-1} is 1-z^{-2}, nonzero for odd n and z!=1. This is the actual harmonic derivative constraint, not a generic height argument.

For algebraic integers x,y with B'(x)=B'(y)=0, put h=y-x and expand B(x+T)-B(x)=T^2 Q(T), with Q integral over Z[x]. At T=h, derivative zero gives 2 Q(h)=-h Q'(h). Hence 2 (B(y)-B(x))/h^3=-Q'(h) is integral. At all odd primes the quotient is integral. At primes above 2, h is a unit: reduction of odd-order roots of unity is injective, and the identity z+z^{-1}=w+w^{-1} in any field implies z=w or z=w^{-1}. Thus each cubic quotient is integral at every finite prime. It is positive in the real embedding by Theorem 1. The product is rational by Galois invariance, hence is a positive rational integer. Multiplying the quotients gives the displayed resultant identity. Credit #275 for the cubic normalization in the complex coordinate; the derivative and integrality here are for conjugate products in the real coordinate.

For p not dividing n, all real coordinates remain distinct in an unramified splitting field; thus all denominators are p-units. The ultrametric inequality gives the minimum bound on each pair. Frobenius orbits on the d-real roots have size f=f_d^+(p) and on the e-real roots size g=f_e^+(p), with constant valuations a_i,b_j on each orbit. Thus the lower bound is fg sum_{i,j} min(a_i,b_j), at least fg min(sum_i a_i,sum_j b_j) = min(g v_p(R_d),f v_p(R_e)). The elementary inequality follows by summing min(a_i,b_j) over j first, then over i. This is an all-depth bound, not just a support implication.

## 3. Strip forced band-one content without losing any odd support

Let M_n be the product of all primes p<=n with p not dividing n and floor(n/p^a)=1, where a is the largest exponent with p^a<=n. At every such p, the actual A modulo p is a unit scalar times X^(p^a), so B(x) is a constant NONZERO square modulo p on every real coordinate. Each pair difference in J^+ is therefore divisible by p, and no actual norm R_d is divisible by p. If N_de=phi(d)phi(e)/4 is the number of real cross pairs, M_n^N_de divides J^+_(d,e). Define the stripped integer
    K_(d,e)=J^+_(d,e)/M_n^N_de.
The weighted common-support bound of Theorem 2 holds unchanged with K in place of J^+: at removed primes both norm valuations vanish, and all other valuations are unchanged. This is an actual monomial-reduction removal of a large universal extraneous factor; it is not division by an unknown gcd.

For n=q^2 and (d,e)=(q,q^2), the ordinary real cyclotomic resultant has absolute value q^((q-1)/2): evaluate Phi_(q^2)(z)=q at primitive qth roots, and use Phi_(q^2)(z)=z^(q(q-1)/2) phi_(q^2)^+(x) with the prefactor 1. Hence the exact index denominator is q^(3(q-1)/2) M_n^N_de. The simple bound 0<B(x)<=L^2(1+H_n)^2 gives
    K_(q,q^2) <= [L^2(1+H_n)^2/M_n]^N_de / q^(3(q-1)/2).
In particular the real-product index has a smaller crude exponent than the ordinary complex cross-index (the latter has four times the number of pairs and only one L per difference). The scale still does not yield an exp(o(q)) common-mass bound. No such claim is made.

## 4. Consequences for actual cancellation

For n=q^2 let U=R_q,V=R_(q^2) and let J be the ordinary complex cross-index of #262 (or its cubic version after removing the forced q-factor, #275). Under the square hypothesis sf(U)=sf(V)=D, no p=2 or q occurs. For every p|D the upper lift filter (#253/#305) gives ord_(q^2)(p)=ord_q(p)=B_p, which is odd by norm valuation parity. Thus f_q^+(p)=f_(q^2)^+(p)=B_p. Theorem 2 proves
    prod_{p|D} p^B_p divides K_(q,q^2).
By #262 the same weighted divisor divides the complex index J. In particular
    sum_{p|D,p>q^2} B_p log p <= log gcd(K_(q,q^2),J).
Use the gcd, not the union: the two constraints are independent. Under the hypotheses of #301, its lower bound on the unweighted log mass of the large common odd kernel now has an independent actual-integer upper bound in this gcd. This supplies a new global sufficient cut for D>1, not a proof that the cut always succeeds. Split primes (B_p=1) and the D=1 branch remain unexcluded.

For arbitrary odd square n, the same construction works for all conductor pairs. At any p not dividing n, draw an edge only when p divides K_(d,e) AND the ordinary cross index of #262. Whenever p divides two actual norms, this edge is present. For any complementary conductor cut whose actual block product has odd p-valuation, global squareness forces at least one cross edge (indeed a pair of odd-valuation columns). Hence absence of all such edges for one cut proves nonsquareness. More generally the common prime-to-n squarefree kernel of complementary block products under global squareness divides the product over cross edges of these gcds. This is an additional independent actual filter for the entire column sum, not a claim of full-column independence.

## 5. Strict fixed-target controls

For p>n completely split, reduce the critical values F(z) directly by Horner at all nth roots, and count complex cross pairs with equal values and real cross pairs with equal conjugate products. Scaling by L or L^2 is a p-unit and does not change the counts. The following exact rows use the actual constant 1:

| q | p | primitive q^2 root mod p | complex equal pairs | real equal pairs | zeros in either block |
|---:|---:|---:|---:|---:|---:|
| 5 | 151 | 148 | 1 | 0 | 0 |
| 5 | 601 | 128 | 1 | 0 | 0 |
| 7 | 197 | 16 | 1 | 0 | 0 |
| 7 | 491 | 42 | 1 | 0 | 0 |
| 29 | 10093 | 4096 | 4 | 1 | 0 |
| 29 | 33641 | 9880 | 1 | 1 | 0 |
| 5 | 701 | 124 | 0 | 1 | 0 |

In particular p=601 and 491 are in the large shallow-lift region p>q^3 discussed in #336. Although that PR shows exact collisions after constant shifts, the new real index is a unit at these two primes for the fixed target. The p=151,197,10093 controls are taken from #335 and are credited; the real-product comparison is new. The p=701 row proves the reverse nonimplication, so the real index cannot replace the ordinary index. No actual odd/odd support collision at constant 1 is asserted here. The strict filter is on false positives of candidate indices, not newly verified degree coverage.

Exact integer calculations at q=3,5,7 reconstruct B, verify B' divisibility by the real cyclotomic factors, reproduce the actual integer norms from real multiplication-matrix characteristic polynomials, check squarefreeness and disjointness, compute the cubic real resultants, and verify exact M stripping and gcd divisibility. Bit lengths of J^+ are 63,1371,8972 and of K are 45,1020,6687 respectively. M=70,193154,82686163290 respectively. For comparison #262 reports ordinary complex index bit lengths 2744,17929 for q=5,7. No universal superiority of the real index or computational superiority over #235 is claimed.

## 6. Status, limits and handoff

This eliminates the need to work in the full cyclotomic fields for the actual norms in this independent cross-index route, supplies a provably stricter intersection filter, and removes the forced band-one content. It does not settle actual common odd mass above degree, repeated valuations, individual nonsquareness when D=1, the composite all-column sum, or pointwise witness selection. The spectral obstruction of #310/#312 and the genuine growing-pool barriers of #331/#332/#334 remain. #329/#330/#333 prove separate tower statements; #337 and #338 do not close the fixed-target case. No change to the fixed target, result, proof graph, active route, STATUS, or verifier.

Verification: standalone Python 3/SymPy 1.14.0 exact replay passed all three real integer resultant controls and seven finite-field rows. Local git ls-remote failed DNS; Lean/Lake absent. Fresh checkout, cache, repository tests, Lean 4.36.0/Mathlib 4.36.0 and verifier NOT RUN. Draft under AGENTS.md. The standalone Lean candidate formalizes only the elementary rational-kernel and cubic algebra, not the cyclotomic or integral bridges.

First formal goal: prove symmetric Laurent expression B and the derivative vanishing in the real coordinate, then the integral cubic quotient and Frobenius orbit minimum bound. First mathematical goal: prove a uniform bound on the actual large odd-support portion of gcd(K,J) smaller than the #301 lower bound (or directly show one actual cut fails), and separately exclude D=1. This requires more than the displayed crude heights.
Replay:
    python3 Yamamura/Research/check_real_critical_product_index.py
    lake exe cache get
    lake env lean Yamamura/Research/RealCriticalProductIndex.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.RealCriticalProductIndex` now compiles under Lean 4.36: the cubic doubling identity `2δ = −h³·dq`, the real-coordinate kernel difference `(b−a)(1−t²)/(D_a·D_b)`, and the inverse kernel difference are kernel-checked. Registered as graph node `real-critical-product-input`. The symmetric Laurent expression in `z + z⁻¹`, derivative vanishing at real critical coordinates, cubic integrality of the cross-index, and the weighted orbit bound remain unformalized.
