# Synchronous real/complex critical-value collision index

Refs #1 (target, exploration; scope comment 7548419165), #235/#253/#254/#255/#283/#284/#315/#323/#338/#340/#341/#342/#348. Primary role: mathematical research. No universal proof or new degree coverage.

## Exact integral index
Let n>1 be odd, L=lcm(1,...,n), A=L(1+sum X^j/j). For distinct d,e>1 dividing n, use the finite free integral algebra
C=Z[X,Y]/(Phi_d(X),Phi_e(Y)).
The classes x,y are units; write a=A(x), b=A(y), a'=A(x^-1), b'=A(y^-1), D=a-b, E=aa'-bb'. Define T=[C:(D,E)] (index of the additive ideal) and Z=[C:(a,b)].

Both indices are finite. Indeed over C the algebra splits into ordered primitive root pairs. The real part of F(z) at nonidentity nth roots strictly increases with Re z: use F(z)=1+integral_0^1 (1-t^n) z/(1-tz) dt and derivative (1-t²)/(1-2t Re z+t²)^2. Distinct conductor roots cannot have equal real coordinate (equality would give z=w or w^-1). Thus D is nonzero on every pair. The quotient by D is finite; both stated indices divide its order. The identity E=a'D+b(a'-b') implies (D,E)=(D,b(a'-b')). Also (D,E) is contained in (a,b), so Z divides T. The latter index is the order of the tensor product of the two integral cyclotomic quotients by their actual harmonic values. No auxiliary norm is substituted.

If Jc is the absolute determinant of multiplication by D and Jr is the absolute ordinary real cross resultant of the critical-product minimal polynomials of #341, then T divides both Jc and Jr^4: the determinant of multiplication by E is the fourth power of the real cross resultant, since every ordered real pair has four orientations. All determinants are nonzero by strict real-product monotonicity in #341. At p not dividing n, the cubic and raw cross indices have identical valuations because the root-coordinate differences are units; #341's band-one stripping also loses no actual common support. Consequently the intersection filter may be strengthened by adding the condition p|T. This is not the same as intersecting rational supports: both equalities must occur on the same oriented pair.

## Exact all-depth local formula
For p not dividing n, choose a finite unramified splitting extension of Q_p of degree a multiple of ord_lcm(d,e)(p), with ring O. The tensor algebra over O is a product of O over all ordered pairs (z,w), by separability of the cyclotomic reductions and the CRT. Smith elementary divisors show that base change preserves the length when measured over O (not over Z_p). Therefore
 v_p(T)=sum_(z,w) min(v_p(D),v_p(E)),
 v_p(Z)=sum_(z,w) min(v_p(a),v_p(b)).
Use normalized v_p(p)=1. Put u=min(v_p(a),v_p(b)), h=v_p(a-b), h'=v_p(a'-b'). From the ideal identity above,
 min(h,v_p(E))=min(h,v_p(b)+h')=u+min(h-u,h').
Indeed h>=u; if h=u this is immediate, and if h>u the two original valuations coincide and v_p(b)=u. The same statement holds at any truncated precision, with the truncated valuation of zero equal to the precision. Thus v_p(T/Z) is exactly the sum of residual inverse-equality terms, not a heuristic collision estimate. A nonzero common residue a=b requires the inverse values to agree as well to contribute to T. Actual common zeros always contribute.

Group primitive roots into Frobenius orbits of respective lengths f=ord_d(p), g=ord_e(p). If their actual values have valuations a_i,b_j, then
 v_p(T)>=fg sum_i sum_j min(a_i,b_j)>=fg min(sum_i a_i,sum_j b_j)
 =min(g v_p(R_d),f v_p(R_e)).
The second inequality follows by repeated min(x,y+z)<=min(x,y)+min(x,z). In particular if both norm valuations are odd, f,g are odd and p^(fg)|T. The bound is for every conductor pair at every unramified p, including p<=n; ramified p|n are not covered by this formula.

## Whole-row matching obstruction
For every p not dividing n draw an edge d--e only if p divides T, and for odd-row candidate edges require v_p(T)>=ord_d(p)ord_e(p) (and odd orbit sizes). This contains every actual odd/odd pair. If the full product is square, its set of odd columns at p has even size, and admits a perfect matching in this graph. Every partition cut with an odd number of actual odd columns on one side requires at least one edge crossing. More quantitatively, for any such matching the sum of f_d f_e over matching edges is bounded by the sum of v_p(T) over those edges. One may combine this bound with the independent weighted bound of #341, not replace it. This avoids assuming rank growth or inheritance after adjoining neutral factors (#323/#338).

This does not guarantee a cut violation. In particular there is no bound on the remaining shared-prime mass and no exclusion of all-even rows; #348 controls selected block signs, not the complementary sign. No proof of the desired all-one nonzero image, including p|n, is claimed.

## Fixed actual controls
The exact harmonic values are reduced modulo p (L is a unit for p>n); the count of equal real products is the oriented count divided by four. At n=441=21² in the third dyadic quarter, p=883, primitive root of order 441 equal to 4, the counts (complex, real, synchronous) are:
- (d,e)=(21,49): (1,1,0)
- (7,441): (1,1,0)
- (63,147): (3,3,0).
At n=841,p=33641,g=9880,d=29,e=841: (1,1,0). The last row is a control against #341's known two-index intersection. These are strict false-positive exclusions, not actual odd/odd collisions or new degree coverage.

Python 3.13.5 / SymPy 1.14.0 local replay PASS: four rows, 59,960 oriented pair truncated-depth identities at p² or p³, two exact integer tensor Smith-index checks (n,d,e=9,3,9 and 15,3,5). Initial larger exact Smith-index experiment timed out; excluded rather than claimed. No large integer index or norm factorization computed. Committed script is transcribed from the executed version. Lean 4.36.0 now compiles `Yamamura.Research.SynchronousCollisionIndex` with no `sorry`: kernel-checked grouped minimum inequalities, exact residual valuation formula, hard n=441 dimensions, and replay dimensions. Integral tensor ideals, unramified module lengths, oriented root-pair valuations, common-zero residual exactness, real/complex synchronized indices, Smith index bridges, ramified rows, and actual resultant integration remain unformalized. Local verification: PASS Python/SymPy checker (4 rows, 59,960 oriented pair truncated-depth identities, 2 exact integer tensor Smith-index checks); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md.

First formal goal: check the elementary min inequality and quotient-generator valuation identity, then formalize finite free cyclotomic algebra, unramified splitting and Smith lengths. First mathematical gap: obtain a uniform actual cut violation or sufficiently strong bound on the residual synchronous collision support, and handle ramified rows/all-even valuations. No Target/Result/graph/route/STATUS/verifier changes.

Replay:
    python3 Yamamura/Research/check_synchronous_collision.py
    lake exe cache get
    lake env lean Yamamura/Research/SynchronousCollisionIndex.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.SynchronousCollisionIndex` now compiles under Lean 4.36 and is kernel-checked: the Frobenius-orbit grouping bound `min a (b+c) ≤ min a b + min a c` and the exact local residual formula `min h (b+y) = u + min (h−u) y` (the numerical core forcing equal original valuations). Registered as graph node `synchronous-collision-input`. The integral tensor-ideal algebra, unramified length, and exact same-pair valuation sums remain unformalized.
