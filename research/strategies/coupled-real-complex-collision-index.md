# Pair-coupled real/complex collision index for the fixed actual harmonic norms

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7548349192), #235/#253/#254/#255/#256/#283/#284/#289/#290/#291/#300/#302/#306/#315/#319/#320/#323/#338/#340/#341/#342/#348. Reviewed latest PR metadata through #354, including #349–354. Primary role: mathematical research. This is a strict support filter and all-depth valuation bound, NOT a complete proof, new degree coverage, or universal witness claim.

## 1. Actual critical pair polynomials

Let n>1 be odd, L=lcm(1,...,n), A=L(1+sum_{j=1}^n X^j/j), and R_d=Res(Phi_d,A) for d|n,d>1. For the real coordinate x=z+z^(-1) of an nth root, set
    S(x)=A(z)+A(z^-1), B(x)=A(z)A(z^-1).
Both are in Z[X], by the symmetric Laurent recurrence. For d>1 let X_d be the phi(d)/2 real primitive d-coordinates. Then R_d=prod_{x in X_d} B(x)>0.

For distinct conductors d,e, x in X_d, y in X_e, define the *pair* quadratics
    Q_x(T)=T²-S(x)T+B(x).
Their resultant C_xy=Res(Q_x,Q_y) is the product of the four complex critical-value differences between the inverse pairs at x and y. Write h=B(y)-B(x), t=S(x)-S(y). Direct evaluation of Q_y at both roots of Q_x gives the exact identity
    C_xy=h²+h t S(x)+t² B(x).
Thus in the ring of integers of the common maximal real cyclotomic field,
    (C_xy,h)=(h,t² B(x)).
This is an identity of ideals, not just a residue implication, and uses the fixed actual polynomial throughout.

All these differences needed for the indices are nonzero. Indeed at nth roots F_n(z)=1+integral_0^1 (1-u^n) z/(1-u z) du. Its real part is positive (at least 1-log 2) and strictly increasing in Re(z): the derivative of Re(z/(1-u z)) in Re(z) is (1-u²)/(1-2u Re(z)+u²)^2. Hence S is strictly increasing in real coordinate, and no complex cross difference between distinct real coordinates is zero. For B, expand |F_n|² using the same integral. Its single-integral term strictly increases, and its double-integral term is nondecreasing, since
    Re(1/[(1-u z)(1-v z^-1)])
      = [Re(1/(1-u z))+Re(1/(1-v z^-1))-1]/(1-uv)
and each real part in the numerator is nondecreasing in Re(z). Thus B is strictly increasing, as in #341. These arguments also establish positivity of each R_d.

## 2. Pair-coupled index and exact excess law

For p not dividing n choose a prime of the common cyclotomic field over p and let v be the valuation normalized by v(p)=1. This extension is unramified, so the valuations of its nonzero algebraic integers are nonnegative integers. For x,y define
    a=v(B(x)), b=v(B(y)), H=v(h), T=v(t),
    j_xy=min(v(C_xy),H)=min(H,a+2T).
The second equality follows from the ideal identity. It is stronger than taking a gcd of rational resultants, which permits unrelated pairs to contribute.

Set
    m_xy=min(a,b).
The ultrametric inequality implies H>=m_xy. If a!=b then H=m_xy, and consequently j_xy=m_xy. If a=b, then
    j_xy=a+min(H-a,2T).
In particular in every case
    m_xy <= j_xy <= m_xy+2T.
When T=0 equality holds. Modulo p the condition j_xy>0 is equivalent to either both B(x), B(y) vanish or the two pair quadratics have equal trace and product. Indeed h=0 and C_xy=0 imply t² B(x)=0 in the residue field. This identifies the remaining false positives as pair-polynomial coincidences, rather than independent complex and real collisions.

Define positive rational integers by finite prime products away from n:
    J_de=prod_{p∤n} p^{sum_{x,y} j_xy},
    U_de=prod_{p∤n} p^{sum_{x,y} m_xy},
    T_de=prod_{p∤n} p^{sum_{x,y} v(S(x)-S(y))}.
The sums are independent of the prime over p because all pairs are permuted by Galois. Finiteness follows from the nonzero integral products of the differences; equivalently J_de is obtained from the Galois-invariant product of the pair ideal gcds (discard ramified primes). No extraction of a nonintegral norm root is required.

The exact excess bound is
    U_de | J_de,     J_de/U_de | T_de².
In particular, at primes not dividing T_de, J_de measures the exact summed shared valuations, not merely an upper estimate. The integer U_de is a theoretical comparison quantity, not a new efficient way to factor the actual norms.

Also J_de divides BOTH the prime-to-n ordinary complex cross index and the prime-to-n real cross index of #341. The first product is exactly prod C_xy and the second prod h up to sign; the cubic denominator is a unit at p∤n because reduction is injective on prime-to-p roots of unity and on real coordinates modulo inversion. The band-one stripping of #341 does not remove any J_de support: at a band-one p∤n, A mod p is a nonzero scalar times X^(p^a), and all distinct roots remain distinct under that power, so every C_xy is a unit. Hence J_de divides the prime-to-n gcd of the ordinary complex index and the stripped real cubic index. Crucially, this divisibility is strict in actual hard composite degrees (Section 4).

## 3. All-depth global cut bound for arbitrary odd composite squares

At an unramified p, let f_d^+ be the least k>=1 with p^k=±1 mod d. Frobenius permutes X_d in orbits of size f_d^+. Group a_x,b_y by their orbits. The inequality
    sum_{i,j} min(u_i,v_j) >= min(sum_i u_i,sum_j v_j)
for nonnegative integers follows from sum_j min(u,v_j)>=min(u,sum_j v_j), followed by the same inequality on i. Consequently
    v_p(J_de)>=v_p(U_de)
      >=min(f_e^+ v_p(R_d), f_d^+ v_p(R_e)).
This reproduces the all-depth lower bound from #341 with a strictly smaller possible upper index; the real-orbit normalization is unchanged.

For any complementary conductor blocks D=S disjoint union H, put R_S=prod_{d in S} R_d and R_H=prod_{e in H} R_e. A second application of the same elementary minimum inequality proves
    gcd(R_S,R_H)_{prime-to-n} | prod_{d in S,e in H} J_de.
Under the square hypothesis, any p∤n having odd valuation in R_S must also have odd valuation in R_H, so there is a pair of odd columns connected by the J_de edge. More generally at every p∤n build the graph whose vertices are all conductors and whose edges mean p|J_de. All p-singular conductors form a clique, since a positive valuation in each gives at least one positive m_xy. Thus if the true parity sum of any component is odd, the all-one row is nonzero. This refines #255/#315/#341's over-approximation by a strict pair-coupled filter. It does not assume independence of the columns, rank growth under inflation, or survival of an old local witness; #323/#338 remain consistent.

This works for arbitrary odd n, including all composite square factorization types. Ramified p|n are NOT controlled by this index. The missing theorem is a uniform actual common-support or trace-excess bound strong enough to force an uncancelled parity row (or an independent degree-adaptive witness). The theorem does not guarantee the existence of a suitable cut or exclude an all-even matrix. #348's proper-block simultaneous sign theorem does not control the complement, and the finite/growing escape and inflation obstructions (#323/#338/#342) are not bypassed here.

## 4. Exact controls

At p>n split in the needed conductors, evaluate the fixed F_n at the primitive roots directly (L is a unit). Count complex equal pairs, real equal pairs (one per inverse pair), coupled real pairs with both conditions, and actual pairs with both B values zero:
    
    n       p      d    e     complex real coupled actual
    441     883    7    441      1     1    0      0
    441     883    21   49       1     1    0      0
    441     883    49   441      9     6    0      0
    441     883    63   147      3     3    0      0
    441     883    63   441     17     2    0      0
    441     883    147  441     34     1    0      0
    441     2647   21   147      2     1    0      0
    441     2647   49   441      3     1    0      0
    841     10093  29   841      4     1    0      0
    841     33641  29   841      1     1    0      0

Both previous rational indices are divisible by p in all ten rows, while the new J_de is a p-unit. The n=841 ordinary/real counts overlap #341 and are credited; the new assertion is the lack of a coupled pair. The n=441 controls include genuinely mixed conductors. They do not claim newly solved degrees.

Positive actual collision control from #256: n=3579²=12809241, p=19, d=3,e=9. Both conductors split in F_19; use the leading-band polynomial H_5(X^(19^5)), obtained from p^5 F_n mod 19 by dropping coefficients of positive p-valuation. The unit scalar L/19^5 does not affect zero or equality. Counts are 2,1,1,1 respectively. This preserves a genuine known common singularity, not just a synthetic model. We do not independently compute its depth-two valuation.

Python 3.13.5 standard-library standalone replay passed 10 strict controls, one actual collision, 4096 valuation inequalities, 4096 exact quadratic resultant identities, and 8576 exact local excess checks. The script uses exhaustive small integer tuples and four primes for the algebraic controls, and checks the exact support decomposition at every modular pair. Full huge integer norms not computed. No external dependencies in the checker.

## 5. Status and handoff

No complete proof; no new universal degree coverage. Target/Result/proof graph/STATUS/route/verifier unchanged. Lean 4.36.0 now compiles `Yamamura.Research.CoupledCriticalIndex` with no `sorry`: kernel-checked four-root polynomial identity, grouped minimum inequalities, exact hard collision dimensions, and replay dimensions. Pair ideal identities, unramified valuations, trace excess formulas, same-pair integer index construction, complementary-block gcd bounds, actual cyclotomic resultants, and ramified-prime extensions remain unformalized. Local verification: PASS Python checker (10 strict controls including eight n=441 rows, 1 surviving actual collision n=3579²,p=19, 4096 valuation inequalities/quadratic identities, 8576 exact local excess checks); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully.

First formal goal: compile the standalone candidate, then formalize the quadratic resultant ideal equality, unramified valuation of the ideal gcd, Galois invariance, and orbit bounds. First unresolved mathematical goal: quantitatively bound the actual pair-coupled indices or trace-excess and private odd support for every hard degree, including ramified rows and all-even possibilities.

Replay:
    python3 Yamamura/Research/check_coupled_critical_indices.py
    lake exe cache get
    lake env lean Yamamura/Research/CoupledCriticalIndex.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.CoupledCriticalIndex` now compiles under Lean 4.36 and is kernel-checked: the pair quadratic cross-resultant identity `(C,h) = (h, t²·B(x))`, the minimum lower bounds, and hard dimensions. Registered as graph node `coupled-critical-input`. The pair ideal identity, unramified valuations, all-depth excess formula `j = a + min(H−a, 2T)`, and global divisibility `U_de ∣ J_de ∣ U_de·T_de²` remain unformalized.
