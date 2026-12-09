# Ramification-tolerant actual single-coordinate valuation rows at 47, 67 and 73

Refs #1 (scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549185114), #315/#323/#338/#340/#341/#342/#348/#357/#358/#360/#365/#367/#368/#372. Primary role: mathematical research, target/exploration. Credit #368 for the unramified single-coordinate method and irrational-rotation argument, #372 for concurrent general ramified-fibre work. The delta here is the elementary two-digit shallow condition that permits arbitrary ramification, and three new explicit band certificates. No priority claim for the general harmonic prefix or ramified transfer. No universal solution, new frontier or formal graph promotion.

## Theorem (paper proof)

Let n=s² be odd, L=lcm(1,...,n), A=L(1+sum X^j/j), R_d=Res(Phi_d,A) for d>1 dividing n. Let p be one of 47, 67, 73, a=v_p(n), e=floor(log_p n), m=floor(n/p^e), b=floor(n/p^(e-1))-mp. Assume e>=max(2,a+1). In each following row assume D|s and b is not an exceptional digit:

|p|m|D|exceptional b|
|---:|---:|---:|---|
|47|5|23|18,23,27|
|67|4|11|17,36|
|73|4|9|none|

Then for every conductor d>1 dividing n,
    v_p(R_d) mod 2 = 1 if d=D, and 0 otherwise.
More precisely v_p(R_(D p^j))=phi(p^j) for 0<=j<=a (phi(1)=1). For p=73 all other R_d are p-units. No restriction on additional prime factors or their exponents, and p may divide s with any exponent subject to the stated inequality. Thus v_p(P_n) is odd, and the actual discriminant is not a square. The result applies in particular to all hard-quarter odd composite squares satisfying these explicit local conditions.

## 1. Two-digit ramified fibre lemma

Write H_m(Y)=sum_(j=1)^m Y^j/j. In the p-integral polynomial ring, for e>=2,
    p^e F_n(X) = H_m(X^(p^e)) + p sum_(1<=j<=mp+b, p∤j) X^(j p^(e-1))/j (mod p²).
Indeed only denominators of valuation e and e-1 can survive; the constant p^e vanishes. A differs by the p-unit L/p^e, which changes no valuations.

For a conductor d=p^j c, p∤c, j<=a, any primitive dth root z factors uniquely as a primitive cth root times a primitive p^jth root (with the order-one convention). Since e-1>=a, z^(p^(e-1)) is an EXACT primitive cth root t; the wild factor has disappeared, not merely reduced to 1. Raising to p^(e-1) permutes the tame roots. Consequently the normalized evaluation mod p² depends only on this tame coordinate, uniformly on all wild fibres. Reduction mod p is H_m(t)^p. If the reduction of t is not a root of H_m, the evaluation is a unit.

Suppose among nonzero odd-order roots of H_m in the algebraic closure of F_p there is exactly one with odd Frobenius degree, and that root y is split, with order D>1. All other singular odd-order tame orbits have even residue degree. The cyclotomic ideal norm formula holds also for ramified d: v_p(R_d)=sum_(P|p) f(P/p) v_P(A(zeta_d)), with the ideal valuations integral. The residue degree is ord_c(p) (order modulo 1 defined as 1), and the ramification index is phi(p^j). For c!=D every possible singular contribution has even residue degree; hence its integer norm valuation is even, without any bound on local depth. The order-one coordinate is nonsingular because y!=1 and the hypothesis excludes other odd-degree odd-order roots.

For c=D the tame field splits at p, because D|p-1. Exactly one prime has t reducing to y, and every other local factor is a unit. At that prime t is the unique Teichmuller lift of y, satisfying t^p=t, and if the displayed two-digit evaluation has normalized valuation exactly 1 then the corresponding ideal valuation is phi(p^j). Thus v_p(R_(D p^j))=phi(p^j); this equals 1 at j=0 and is even at j>0. This proves the whole-row conclusion, including all ramified conductors. No independence or complement-neutrality assumption is used.

## 2. Finite certificates

The following factorizations are H_m(X)/X over F_p, including the scalar 1/m:
    p=47: (X+1)(X-12)(X²-23X-20)/5.
    p=67: (X-14)(X²-7X-29)/4.
    p=73: (X-4)(X+27)²/4.
The two quadratics have nonsquare discriminants (609 mod 47 and 165 mod 67). At 47 the other linear root -1 has even order. At 73 the other linear root -27 has even order: its ninth power is not 1. The desired roots 12,14,4 have exact orders 23,11,9 respectively. Thus the odd-degree singular hypothesis holds; at 73 there are no other odd-order nonzero roots of any degree.

Let t mod p² be y^p mod p², the Teichmuller lift. Put h=H_m(t)/p mod p (take the canonical residue of H_m(t) mod p² and divide by p), C=sum_(r=1)^(p-1) y^r/r mod p. Break the second sum into full blocks of length p and a last block of length b. Since y^p=y, the divided evaluation residue is
    E_b = h + C sum_(i=0)^(m-1) y^i + y^m sum_(r=1)^b y^r/r (mod p).
This formula uses the actual normalized polynomial at the fixed constant 1, including its vanishing at this precision. It is not a model auxiliary factor. All possible b are checked by the recurrence E_(b+1)=E_b+y^(m+b+1)/(b+1) mod p.

|p|t mod p²|h|C|E_0|zero digits|
|---:|---:|---:|---:|---:|---|
|47|623|21|21|33|18,23,27|
|67|2493|38|7|20|17,36|
|73|734|24|68|37|none|

The companion checker independently compares the block formula with the direct prefix sum for every digit, verifies all factorizations and exact orders, and tests actual hard-quarter square roots with a=0,2,4. This proves the theorem by the fibre lemma. Since R_d are positive odd integers, the nonzero row is a genuine rational nonsquare witness. For n odd square, disc(F_n)=n L^(1-n) P_n and the prefactor is a rational square.

## 3. Infinitely many hard composite squares, for every fixed even ramification exponent

Fix any row and any even a>=0. The digit b=0 is allowed in all rows. Its degree interval is [m p^e,(m+1/p)p^e). Because log_2 p is irrational, the fractional parts of e log_2 p are dense, with infinitely many visits to each open interval. Choose a small closed subinterval of (m,m+1/p); by choosing the phase so its logarithmic image lies strictly inside (log_2(3/2),log_2(7/4)) modulo 1, infinitely many e place that scaled subinterval inside the third dyadic quarter (shrink it if necessary). Its square-root interval has length a positive constant times p^(e/2). The progression s=D p^(a/2)(1+2p t), t>=0 integral, has fixed step, odd roots and exact v_p(s)=a/2. Hence that interval contains such roots for every sufficiently large admissible e. They are composite for large e, satisfy e>=max(2,a+1), and all are certified. This proves infinitely many hard composite degrees for each row and each fixed even a. It does not prove every e or every n is covered.

## 4. Reproducible evidence and limits

Nine actual hard-quarter roots (not claims of first coverage):
- p=47: s=115,5405,10923505, a=0,2,4.
- p=67: s=80267,80333,5184795, a=0,2,4.
- p=73: s=1269,7265763,7338033, a=0,2,4.

The local Python 3.13/SymPy checker passed all 187 digit comparisons and nine actual two-digit prefix controls, including two independent full coefficient sweeps for n<2,000,000. An initial checker used the unnecessarily strong quadratic-nonresidue test for the other linear root at 73; it was corrected to the exact odd-part exponent test, then the complete checker passed. No full huge norm was computed. A broader exploratory factor scan timed out and is not used.

Lean 4.36.0 now compiles `Yamamura.Research.RamifiedSingleCoordinateRows`: kernel-checked inverse/harmonic/geometric digit tables, p² lifts, base residues, exceptional next digits, order/quadratic-discriminant checks, exact hard-degree dimensions, and replay dimensions. Normalized two-digit substitution, cyclotomic ideal norm parity, fibre valuation layers, unit-vector row extraction, and the actual discriminant bridge remain unformalized. Local verification: PASS Python/SymPy checker (187 next-digit residues, 9 actual hard-degree prefix controls including a=2,4, two direct full coefficient sweeps); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md. No edits to fixed Target, Result, graph, route, status or workflow. The all-even case is excluded on the displayed families because v_p(R_D)=1, but not universally. #323/#338/#342 escape and #348 complement sign issue remain. First mathematical obligation: for every remaining hard square outside these local conditions, find an actual odd row or prove global noncancellation, including the possibility that every column has trivial squarefree kernel. First formal goal: compile the finite arithmetic candidate, then formalize the two-digit coefficient congruence and ramified cyclotomic ideal-norm parity.

Replay:
    python3 Yamamura/Research/check_ramified_single_coordinate_rows.py
    lake exe cache get
    lake env lean Yamamura/Research/RamifiedSingleCoordinateRows.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.RamifiedSingleCoordinateRows` now compiles under Lean 4.36 and is kernel-checked: exact Newton lifts, base digits, and exception tables — 47 exceptions `{18,23,27}`, 67 exceptions `{17,36}`, 73 exceptions none, plus order and discriminant digit checks. Registered as graph node `ramified-single-coordinate-input`. The normalized two-digit substitution and ramified cyclotomic ideal-norm parity bridge remain unformalized.
