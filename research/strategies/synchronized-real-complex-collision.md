# Synchronized real/complex collision ideals for actual harmonic norms

Refs #1 (target/exploration; scope comment 7548357449), #231/#234/#235/#253–#256/#283/#284/#289–#291/#300/#302/#306/#315/#319/#320/#323/#338/#340–#342/#348; concurrent #354–#357 reviewed after initial submission. Credit #356 for the independently derived aligned ideal gcd in the prime-square case, and #357 for the reciprocal-projective index. The distinct contribution here is the trace/constant-term ideal identity, arbitrary composite-conductor cut, exact composite controls and the aligned triple ideal below. Primary role: mathematical research. This is a strict refinement of #341, not a full proof. No graph/Target/Result/route/verifier edits.

## Actual pairwise index

Let n>1 be odd, A=L F_n with L=lcm(1,...,n), K=Q(zeta_n). For a nonidentity real cyclotomic coordinate x=z+z^-1 define a=A(z), b=A(z^-1), T_x=a+b, B_x=ab. These lie in O_K; T,B are independent of the representative. The actual R_d is the product of B_x over the real primitive d-coordinates, as in #341. For distinct conductors d,e>1 and real coordinates x,y, write c=A(w), h=A(w^-1), D=B_x-B_y, E=T_x-T_y and C=(a-c)(a-h)(b-c)(b-h). The latter is the resultant of the two monic quadratics with coefficients (-T_x,B_x), (-T_y,B_y), and is also orientation-independent.

Exact algebra gives
    C = D^2 - T_x E D + B_x E^2.
Thus in O_K, (D,C)=(D,B_x E^2), where parentheses denote the generated ideal. This is an identity of ideals, not just a mod-p test.

For p not dividing n choose any prime P over p, normalizing v_P(p)=1 (unramified). Define
    j_p(d,e)=sum_(x,y) min(v_P(D),v_P(C)),
    J_sync(d,e)=prod_(p not dividing n) p^j_p(d,e).
Use v(0)=infinity. D is nonzero in characteristic zero by #341's strict order, so these sums are finite and have finite prime support. Galois invariance of the set of ordered cross pairs makes j_p independent of P; it is a nonnegative integer. Equivalently multiply the ideals (D,C) over all pairs, then take the prime-to-n part of the resulting invariant ideal; it descends to the rational ideal (J_sync) away from n.

For p not dividing n, the cubic denominators in #341 and the ordinary complex index are units. Consequently j_p <= min(v_p(J_real),v_p(J_complex)), since the sum of minima is at most the minimum of the sums. Here J_real may be the unstripped cubic index and J_complex the ordinary complex cross-index. At removed band-one primes the actual norms are units, so those primes can be stripped from J_sync too, without losing any actual common support. No claim is made that the unstripped synchronized index divides the stripped real index at those primes.

## All-depth comparison with actual common support

Set U=v_P(B_x), V=v_P(B_y). Then v_P(D)>=min(U,V) and v_P(C)>=min(U,V): the four factors of C have valuations at least min of the corresponding individual valuations, and for nonnegative lists alpha=(v(a),v(b)), beta=(v(c),v(h)), sum_(i,j) min(alpha_i,beta_j)>=min(sum alpha,sum beta). To prove the latter, sum over j first using sum_j min(t,beta_j)>=min(t,sum beta), then sum over i. Therefore
    min(U,V) <= min(v_P(D),v_P(C))
                 <= min(U,V)+2 v_P(E).
The upper bound follows from the ideal identity: min(v(D),v(C))=min(v(D),U+2v(E)), while min(v(D),U)=min(U,V). The inequalities extend with the infinity convention. In particular if the trace difference is a p-unit, the synchronized local multiplicity equals the actual minimum. Mod p the exact collision condition is
    D=C=0 iff (B_x=B_y=0) or (B_x=B_y and T_x=T_y).
Thus false positives at the synchronized level have identical trace and product, i.e. identical unordered critical-value pairs, rather than merely unrelated collisions in two indices. This distinction uses the actual constant 1 in the numerical controls.

For each conductor let f_d^+(p) be the real residue orbit size. Summing the lower bound on Frobenius orbits as in #341 gives
    j_p(d,e)>=min(f_e^+(p)*v_p(R_d), f_d^+(p)*v_p(R_e)).
In particular an edge between odd-valuation columns must occur in the synchronized graph. For any complementary conductor cut S,H, summing the weaker unweighted pair bound gives
    sum_(d in S,e in H) j_p(d,e)
       >= min(v_p(prod_S R_d), v_p(prod_H R_e)).
If the total product is square and a prime-to-n row has odd sum in S, it also has odd sum in H; at least one cross edge has positive j_p. Equivalently an odd row sum on a connected component of the synchronized graph forces the full row sum odd provided all other components have even sum, or if the component is the only component containing any odd entries. In general an odd component alone does NOT exclude cancellation between distinct components at the same prime: two odd components would be possible in an arbitrary overapproximation, but not here, since all positive-valuation columns form a clique by the bound. Hence at most one component contains any positive-valuation columns. This proves the component certificate without assuming independent ranks, inherited witnesses, or neutral-factor nonexistence.

Under global squareness, the prime-to-n common odd kernel of a cut divides the product of the synchronized indices over its cross pairs. It is strictly more selective than the #341 gcd bound; no uniform small-height estimate or guarantee of an odd component is obtained.

## Aligned projective refinement (concurrent #356/#357)

Credit #356 for independently aligning the real and complex cubic ideals for prime-square n, and #357 for the reciprocal-projective cubic determinant on composite conductors. Work away from n, so all cubic denominators are units. In the same real pair, write Q1=a*h-c*b and Q2=a*c-h*b, the two oriented projective determinants. Their product H is orientation-invariant up to sign and satisfies
    H = B_y T_x^2 - B_x T_y^2
      = B_x E(T_x+T_y) - D T_x^2.
Hence the exact triple ideal is
    (D,C,H)=(D,B_x E^2,B_x E(T_x+T_y)).
For p odd its exponent equals
    min(v(D), U+v(E)+min(v(E),v(T_x))),
because (E,T_x+T_y)=(E,2T_x). This is at least min(U,V) by the following direct bound: with individual valuations alpha,beta,gamma,delta, v(H)>=min(alpha+delta,gamma+beta)+min(alpha+gamma,beta+delta)>=min(alpha+beta,gamma+delta). The final inequality follows by expanding the minimum of the four sums. Consequently replacing j by the sum of triple ideal exponents preserves every cut bound. At p=2 use T_x+T_y in the inner minimum without simplification.

The triple is not a stricter mod-p support filter than the aligned double: D=C=0 implies H=0 by the identities (either B_x=0 or E=0). It can nevertheless be strictly stronger in higher precision. For any prime p>=5, take the synthetic integer tuple a=1,b=2,c=1+p,h=2-2p. Then D=2p²,E=p,T_x=3,B_x=2. The double exponent is 2 but the triple exponent is 1; the true common valuation is 0. This is an algebraic control, not an actual harmonic example. If E is divisible by p and T_x is a unit, the triple exponent is min(v(D),U+v(E)), improving the earlier possible error of 2v(E) to v(E). There is no uniform proof that these synchronized trace collisions cannot carry sufficient common mass for the actual harmonic polynomial.

## Exact controls

At split primes p>n, evaluate the fixed F_n directly; the common scaling L is a p-unit. For smaller primes p not dividing n, take q=p^e<=n<pq, m=floor(n/q). Reduction of A/(L/q) is h_m(X^q) for e>0, with h_m=sum_(i=1)^m X^i/i; for e=0 use F_n. This follows termwise since only indices divisible by q survive modulo p. The actual scaling is common and a p-unit. Count real pairs satisfying D=0, C=0, both, both products zero, and both D=E=0.

| n | p | d,e | D=0 | C=0 | both | both zero | D=E=0 |
|---:|---:|---|---:|---:|---:|---:|---:|
|841|10093|29,841|1|4|0|0|0|
|841|33641|29,841|1|1|0|0|0|
|441|883|7,441|1|1|0|0|0|
|441|883|21,49|1|1|0|0|0|
|441|883|49,441|6|9|0|0|0|
|1521|9127|39,507|1|2|0|0|0|
|1521|9127|117,1521|2|9|0|0|0|
|12809241|19|3,9|1|2|1|1|0|

The hard degrees 841 and 441 establish strictness for both prime and composite roots (1521 is a non-hard control). The first two complex/real counts are credited to #341; the synchronized counts are new. The last row is the actual marked-factor collision of #256, correctly retained (no valuation-depth claim from this mod-p row). The three n=441 exclusions are not new global degree coverage. Exact arithmetic checker uses no dependencies beyond Python stdlib. It checks 17,764 four-tuples in small fields and all eight fixed rows.

## Remaining obligation

For arbitrary hard odd composite square n, one still needs an actual degree-uniform cut with odd valuation and no compensating support, or a universal bound/character argument implying such a cut. In particular #348's complementary signs are not controlled, ramified primes are not analyzed here, and the synchronized index does not force any factor to be nonsquare. #323/#338's neutral and preserved rows remain compatible with this theorem. No complete proof, no new degree coverage, no claim of formal verification. The elementary Lean candidate proves the polynomial identity and exact ideal-membership equivalence via divisibility only; the number-field bridge remains prose.

Replay:
    python3 Yamamura/Research/check_synchronized_collision.py
    lake exe cache get
    lake env lean Yamamura/Research/SynchronizedCollision.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Standalone Python checker ran successfully locally. Lean 4.36.0 now compiles `Yamamura.Research.SynchronizedCollision` with no `sorry`: kernel-checked pair-resultant algebra, synchronized divisibility/zero equivalences, projective product identity, exact hard collision dimensions, and replay dimensions. Invariant ideal descent, orbit counts, unramified ideal lengths, triple-trace refinement valuation, same-pair integer indices, ramified extensions, complementary cut integration, and actual resultant bridges remain unformalized. Local verification: PASS Python stdlib checker (17,764 algebra tuples, 8 fixed rows, 6 synthetic higher-precision controls, 17,764 additional algebra identities; actual n=3579²,p=19 collision retained); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First remaining formal goal: formalize the invariant ideal descent and orbit count.

## Lean verification status

`Yamamura.Research.SynchronizedCollision` now compiles under Lean 4.36 and is kernel-checked: the cross identity `C = D² − T_x·E·D + B_x·E²`, the gcd collapse `(D,C) = (D, B_x·E²)`, and the synchronized pair field zero equivalence. Registered as graph node `synchronized-collision-input`. Invariant ideal descent, the all-depth orbit bound `j_p(d,e) ≥ min(f_e⁺ v_p(R_d), f_d⁺ v_p(R_e))`, and the triple-ideal trace refinement remain unformalized.
