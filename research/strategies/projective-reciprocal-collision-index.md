# Reciprocal-projective cubic index for actual cyclotomic cancellation

Refs #1 (target/exploration), scope comment 7548372181, #231/#234/#235/#253–#256/#283/#284/#289/#290/#291/#300/#302/#306/#315/#319/#320/#323/#338/#340/#341/#342/#348. Primary role: mathematical research. Requested PR metadata reviewed, plus full strategy texts of #315, #341, #348; latest listing reached #353. No claim to have reviewed every patch in all these PRs. Main has no selected route and only README files in strategy/failure directories. This is a partial candidate, NOT a complete proof.

## 1. Actual projective critical-value index

Let n>1 be odd, L=lcm(1,...,n), A(X)=L(1+sum_{j=1}^n X^j/j), and R_d=Res(Phi_d,A)>0 for d>1 dividing n. For distinct d,e>1 dividing n, set

    D(z,w)=A(z)A(w^-1)-A(w)A(z^-1)
    u=(n+3)/2
    Q(z,w)=(zw)^u D(z,w)/(z-w)^3,

where z,w range over primitive d,e roots. Take one representative per orbit of simultaneous inversion (z,w) -> (z^-1,w^-1). Define W_de=abs(product Q(z,w) over those orbits).

**Theorem.** W_de is a positive odd rational integer. It has phi(d)phi(e)/2 factors, is independent of the choice of representatives, and is genuinely independent as an extra filter of the two ordinary/real critical-value indices. Its exact resultant identity is

    W_de^2 = |prod_{z,w} D(z,w)| / |Res(Phi_d,Phi_e)|^3.

Proof. All nth roots are algebraic integer units. A'(z)=L(1-z^n)/(1-z)=0 at every nonidentity nth root. For fixed z the Laurent polynomial D(z,X) has value and derivative zero at X=z. Consequently D(z,X)=(X-z)^2 H(X) with H in Z[z,z^-1][X,X^-1]: multiply by a sufficient power of X and use monic division twice, then divide back by the unit Laurent monomial. At X=w the derivative is also zero since both A'(w) and A'(w^-1) vanish. Thus 2H(w)=-(w-z)H'(w); the cubic quotient D(z,w)/(z-w)^3 is integral at primes of odd residue characteristic (sign immaterial). At primes over 2, odd-order roots reduce injectively, so z-w is a unit. This proves integrality at every finite prime.

Let 2^k<=n<2^(k+1). Modulo 2, A(X)=X^(2^k), since the only index with maximal 2-adic valuation is 2^k. Hence D(z,w) is a unit at every prime over 2: if it vanished, (z/w)^(2^(k+1))=1 in the reduction, impossible for distinct odd-order roots. In particular no factor is zero, without any assertion about monotonicity of complex arguments.

Simultaneous inversion negates D and sends z-w to -(z-w)/(zw). Thus the cubic quotient is multiplied by (zw)^3. Since 2u=n+3, the factor (zw)^u makes Q invariant under simultaneous inversion. The Galois group permutes these orbits, so their product is a rational algebraic integer, odd by the preceding calculation. Taking the absolute value gives the stated integer. Squaring the orbit product and taking absolute values gives the identity (root-of-unity factors have complex absolute value 1).

## 2. All-depth common-valuation bound

For p not dividing n, work in an unramified cyclotomic splitting field with v(p)=1. Write a=v(A(z)), a'=v(A(z^-1)), b=v(A(w)), b'=v(A(w^-1)). All are nonnegative integers, and z-w is a unit. Each inversion orbit satisfies

    v(Q(z,w)) >= min(a+b', b+a')
               >= min(a,b)+min(a',b').

The second inequality holds because each argument of the first minimum is at least the right-hand side. Summing over inversion orbits gives the full complex-pair bound, not half of it:

    v_p(W_de) >= sum_{z,w} min(v(A(z)), v(A(w)))
              >= min(f_e v_p(R_d), f_d v_p(R_e)),

where f_c=ord_c(p). To see the last step, group the roots into Frobenius orbits, each of size f_c with constant valuations a_i,b_j. Then sum over all pairs is f_d f_e sum_{i,j} min(a_i,b_j), and sum_{i,j} min(a_i,b_j)>=min(sum_i a_i,sum_j b_j), by repeated min subadditivity. This works at arbitrary depth. The same index also bounds the real-coordinate pair minimum: grouping four orientations gives

    min(a+b',b+a')+min(a+b,a'+b') >= min(a+a',b+b').

Indeed expanding the sum of minima yields the minimum of 2a+b+b', a+a'+2b', a+a'+2b, 2a'+b+b'. Each is at least min(a+a',b+b'). Thus the two kinds of valuation lower bounds can both be imposed on the new index, although no claim of divisibility of the OLD entire indices by W is made.

In particular the prime-to-n part of gcd(R_d,R_e) divides W_de. At a prime p<=n with p not dividing n and leading band 1, A(X) reduces to a nonzero scalar times X^(p^h). The same injectivity argument as modulo 2 gives v_p(W_de)=0. Unlike the real index #341, there is no forced band-one prime factor in W.

## 3. Complementary cancellation cuts

For every pair d,e use W_de and the ordinary complex and stripped real indices J_de,K_de from #262/#275 and #341. At primes p not dividing n, use the triple filter I_de=gcd(|J_de|,K_de,W_de); one may use the unstripped ordinary complex index, or its cubic version with only certified harmless factors removed. Whenever two actual columns have odd valuation at p, their edge d--e is present in the graph defined by p|I_de. In fact the active columns form a clique. The weighted lower bounds of all three indices hold simultaneously where the corresponding original index bound applies.

For any partition S,H of the conductors, let T=product_{d in S,e in H} I_de. If P_n is square, the prime-to-n squarefree kernel of product_{d in S} R_d divides T. Proof: a prime of odd block valuation has an odd number of active columns on each side under global squareness, hence belongs to at least one cross-edge gcd. This works for arbitrary factorization types of odd square n.

More generally at a nonsingular test prime ell, form the union graph of permitted edges over p!=ell with (p/ell)=-1 and p not dividing n, adding all edges for each ramified p|n with (p/ell)=-1 (a conservative overapproximation). Under global squareness the vector of actual quadratic signs (encoded in F2) must lie in the edge-incidence span of that graph: each even active row can be paired into permitted edges and each contributes only if its prime is a quadratic nonresidue. Thus the sum of signs on each graph component is zero. In combination with #348, any realizable selected-block sign pattern which violates one such component constraint is a certificate. This is a sufficient condition, not an assertion that #348 guarantees such a component. No unconditional complementary-sign control, graph disconnection, or common-mass bound has been proved. Ramified primes must not simply be omitted.

## 4. Strict actual controls

At n=441=21^2 in the third dyadic quarter, split primes p=883 and 2647 give the following pair counts at the FIXED constant 1. The complex count runs over all pairs, real count over each inverse-pair coordinate, and projective count over simultaneous inversion orbits. Primitive 441st roots are 4 and 729 respectively.

| p | d | e | complex equality | real product equality | projective determinant zero | zero roots (d,e) |
|---:|---:|---:|---:|---:|---:|---:|
| 883 | 7 | 441 | 1 | 1 | 0 | 0,1 |
| 883 | 21 | 49 | 1 | 1 | 0 | 0,0 |
| 2647 | 21 | 147 | 2 | 1 | 0 | 0,0 |

All three edges were permitted by the ordinary and real indices and are excluded by W. These are false-positive eliminations, NOT actual odd-valuation collisions or new degree coverage. At the genuine #256 collision n=3579^2, p=19, d=3,e=9, the normalized leading-band 5 calculation gives one zero root on each side and one projective determinant zero, as required. The index does not rule out that genuine collision.

The checker also computes exact integer resultant identities for (n,d,e)=(9,3,9),(15,3,5),(15,3,15),(25,5,25), yielding index bit lengths 123,139,281,2717, and verifies prime-to-n common gcd divisibility, parity and square-root exactness. It checks 4096 valuation quadruples for both inequalities.

## 5. Status and handoff

Local Python 3/SymPy 1.14.0 exact checker PASS. Lean 4.36.0 now compiles `Yamamura.Research.ProjectiveReciprocalCollision` with no `sorry`: kernel-checked complex/real inversion-orbit minimum inequalities, exact hard collision dimensions, and replay dimensions. Laurent divisibility, cubic quotient integrality, inversion invariance, orbit product norms, projective resultant indices, complementary-cut constraints, quadratic-sign graph integration, and actual cyclotomic resultants remain unformalized. Local verification: PASS Python/SymPy checker (4096 valuation quadruples, 4 exact integer resultant identities, 3 strict finite-field controls, 1 genuine collision control n=3579²,p=19); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First formal goal: check that module, then prove integral Laurent division, inversion invariance and finite product norms. First mathematical gap: show a selected actual block with a nonsquare kernel cannot be supported on all admissible cross edges (including ramified ones), or force a nonsingular sign vector violating the complementary component constraint for every residual composite square. The present argument does not solve that problem and cannot assert M_n 1 != 0 universally. #323/#338 neutral inflation and #342 growing local escape remain compatible with the theorem. No Target, Result, proof graph, route, verifier or workflow changes.

Replay:
    python3 Yamamura/Research/check_projective_reciprocal_collision.py
    lake exe cache get
    lake env lean Yamamura/Research/ProjectiveReciprocalCollision.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.ProjectiveReciprocalCollision` now compiles under Lean 4.36 and is kernel-checked: the inversion-orbit complex pair bound `min a b + min ai bi ≤ min(a+bi)(b+ai)` and the real-product pair bound `min(a+ai)(b+bi) ≤ min(a+bi)(b+ai) + min(a+b)(ai+bi)`, plus hard dimensions. Registered as graph node `projective-reciprocal-input`. Laurent divisibility, orbit product integrality of `W_de`, and the complementary cut/quadratic-sign graph test remain unformalized.
