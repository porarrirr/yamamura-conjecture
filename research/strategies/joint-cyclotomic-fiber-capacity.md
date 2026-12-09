# Joint cyclotomic full-fiber capacities and the split-prime obstruction

Refs #1 (target/exploration, scope comment #7542163094), #69/#76/#84/#96, #151/#202/#227/#228/#230–#250, especially #181/#231/#235/#238/#246/#247. Primary role: mathematical research. This is a prose proof candidate and exact arithmetic checker, not a proof of Yamamura. The underlying single-fiber Euler transform is credited to #76 and the existing incomplete-block Euler argument; the delta is simultaneous conductor constraints, their parity-cancellation application, and an explicit obstruction to deriving a universal contradiction from those constraints alone.

## Concurrent work and scope narrowing

PRs #251/#253/#254 appeared while this branch was being prepared and were reviewed immediately after opening #255. Credit #253/#254 for the same above-degree joint bound (1), #253 for the n=441 example, and #254 for the n=25921 example. Section 1 and those two examples are independent overlapping derivations, not a priority or additional improvement claim. The distinct delta is the **weighted incomplete-block bound (2)**, adding the entire equal-length group size and the extra torsion multiplicity, rather than #254's unweighted sum of projected orbit sizes. At n=13689, p=157, L=9, the #254 small-prime bound permits the pair (sum of projected orders 2<=8), but (2) excludes it. The component parity criterion and abstract split-prime consistency construction in sections 4–5 are also the focus of this submission. No claim of pointwise advancement beyond these constraints is made.

## Notation and local support

Let n>1 be odd, A=lcm(1,...,n) F_n, R_d=Res(Phi_d,A) for 1<d|n. These are positive odd integers by #151 and monomial reduction at 2. For n an odd square, disc(F_n)=n*lcm(1,...,n)^(1-n) prod R_d has the same rational squareclass as prod R_d. Write ord_d(p) for the multiplicative order when p is coprime to d.

For p not dividing n, p|R_d implies a primitive d-th root z is a zero of A mod p. The minimal polynomial of z has degree ord_d(p), and if v_p(R_d) is odd then ord_d(p) is odd (norm valuation formula in the unramified cyclotomic extension; #231). When L divides d, d>L and ord_d(p)=L*ord_(d/L)(p), set y=z^L. Its minimal polynomial over F_p(y) is X^L-y, because the extension degree is L. Therefore every root in that fiber is a zero. The entire Frobenius orbit of y consists of full-fiber zeros. Distinct d with the same L give distinct orders d/L of y, so their orbits are disjoint. This disjointness is the simultaneous ingredient, absent from testing each conductor in isolation.

## 1. Above-degree simultaneous budget

Let p>n, L|n, M=n/L and let D be ANY set of distinct divisors d of n with d>L, L|d and ord_d(p)=L*ord_(d/L)(p). If p divides every R_d for d in D, then

    (L+1) sum_{d in D} ord_(d/L)(p) <= M.                   (1)

Proof: work over F_p. For a nonidentity M-th root y define
B_r(Y)=sum_{h=0}^{M-1}Y^h/(Lh+r) for r<L, and
B_L(Y)=Y^(-1)+sum_{h=0}^{M-1}Y^h/(Lh+L).
The entire fiber is a zero of F_n iff every B_r(y)=0, by grouping exponents modulo L and the root bound for a degree-(L-1) polynomial. Let E=L Y d/dY and P(T)=prod_{r=1}^L(T+r). Put
B(Y)=c Y^(-1)+sum_{h=0}^{M-1}Y^h/prod_{r=1}^L(Lh+r),
where c=1/prod_{r=1}^{L-1}(r-L). All denominators are invertible. Coefficient inspection gives [P(E)/(E+r)]B=B_r, where the bracket denotes evaluation of the polynomial P(T)/(T+r), and P(E)B=1+Y+...+Y^(M-1).
The L polynomials P(T)/(T+r) form a basis of degree<L by evaluation at T=-r. Thus a full-fiber zero satisfies E^j B(y)=0 for j<L. The relation P(E)B=Q_M and y!=1, y^M=1 imply E^L B(y)=0 and E^(L+1)B(y)=E Q_M(y)!=0. Triangular conversion between Euler and ordinary derivatives gives multiplicity exactly L+1 for C=Y B at y (p>n and M>1). This is the #76 polynomial, degree M. Distinct conductor orbits above contribute disjoint roots, at least ord_(d/L)(p) per d. Summing multiplicities proves (1). The M=1 case has no qualifying d.

This is stronger than the separate #76 inequalities: it may exclude a pair or a larger set even if every conductor meets its individual bound for every eligible L.

## 2. Simultaneous incomplete-block budget at any leading prime-power band

Let p<=n, p not dividing n, p^e<=n<p^(e+1), m=floor(n/p^e)<p. Then A mod p is a nonzero scalar times H_m(X)^(p^e) with H_m(X)=sum_{i=1}^m X^i/i, by inspecting denominators. Hence the same full-fiber condition uses H_m, not F_n.

Fix L and D as above, write m=Lh+t, 0<=t<L. If m<L then a full fiber is impossible because H_m has degree m and is nonzero. Otherwise partition r=1,...,L into the nonempty groups J_+={1,...,t} and J_-={t+1,...,L}; their common block lengths are a_+=h+1 and a_-=h. For either group J of size j and common length a, simultaneous support requires

    sum_{d in D} ord_(d/L)(p) * (j + [d/L divides a]) <= a-1.    (2)

Proof: H_m(z)=sum_{r=1}^L z^r B_r(z^L), B_r(Y)=sum_{k=0}^{a-1}Y^k/(Lk+r) for r in J. Again full-fiber vanishing implies all B_r(y)=0. Define
C_J(Y)=sum_{k=0}^{a-1}Y^k/prod_{r in J}(Lk+r),
P_J(T)=prod_{r in J}(T+r).
All denominators are nonzero because Lk+r<=m<p; also L<=m<p. The same coefficient calculation gives [P_J(T)/(T+r)](E) C_J=B_r and P_J(E)C_J=Q_a. The deleted-pole polynomials are a basis of degree<j. The triangular Euler derivative relation at y!=0 therefore yields multiplicity at least j. If y^a=1 and y!=1, Q_a(y)=0 and the monic relation yields an additional zero derivative at order j. No factorial issue: j<=L<=m<p, and j+1<=p; when j=p-1 the statement of multiplicity >=j+1 follows from the derivative orders 0 through j (all invertible factorials). Thus every y in the orbit from d has multiplicity at least j+[d/L|a]. The degree of C_J is a-1. Disjointness of the y-orbits proves (2) for each nonempty group separately. If p|n, an analogous necessary bound can be applied only to distinct prime-to-p conductors after reduction; this note does not count repeated wild layers as disjoint.

## 3. Hard-quarter strict examples (candidate support, not actual witness primes)

All three n are odd squares in the third dyadic quarter. Each displayed conductor has odd residue degree and meets the individual bounds for every admissible L, verified by exact order computations.

| n | p | L | simultaneous D | contradiction |
|---:|---:|---:|---|---|
| 441 | 457 | 7 | 49,147,441 | 8*(3+3+3)=72>63 |
| 25921 | 25939 | 23 | 3703,25921 | 24*(33+33)=1584>1127 |
| 13689 | 157 | 9 | 27,351 | m=87; group J_+ size 6, a=10: 6*(1+1)=12>9 |

In the first example any pair meets the displayed L=7 capacity, but all three cannot have simultaneous support. In the second and third examples even the indicated pair is forbidden, although the individual Euler bounds do not exclude either one. The direct small-prime gcd control actually gives degree zero for both factors at p=157. These are strict examples of a necessary-condition improvement, NOT new witnesses or new degree coverage.

## 4. Consequences for global squareclass cancellation

For each odd p let S_p={d>1:d|n and v_p(R_d) odd}. If the discriminant is square then every S_p has even cardinality. Every subset of S_p at a prime p not dividing n must satisfy (1) or (2), for every common eligible L; residue degrees must be odd. In particular if a known odd-valuation factor d cannot share p with any other candidate factor (using all these constraints, or additional actual norm information), it supplies an odd valuation of the full discriminant. This is a conditional witness certificate, not a guarantee of such d,p.

For hard-quarter n divisible by 3, #96 gives R_d=5 mod8 precisely when d=3u with u squarefree; all other R_d=1 mod8. Define marked vertices by that condition. Consider ANY graph containing each pair which can share odd valuation at a prime with (2/p)=-1. It may be constructed using actual support information or a provable over-approximation, with (1)/(2) excluding pairs for particular primes. Under the global square hypothesis, pair the incidences at every such p, obtaining a multigraph contained in this graph. In every connected component the number of marked vertices must be even: summing degrees mod2 yields the handshaking identity and the supplementary law for 2 gives the marked degrees. A component with an odd number of marked vertices therefore certifies nonsquareness without computing the total resultant. This extends the use of the cancellation graph of #96 by simultaneous local capacity filters; it does not assert a component with odd marked count exists.

## 5. Exact obstruction: these simultaneous restrictions alone cannot close the proof

The preceding capacity, order and mod-8 restrictions (even applied together to every prime) admit an abstract squareclass model. This explains why this route does not itself discharge the pointwise obligation. For any odd square n in the hard quarter with 3|n, there are 2^omega(n) marked factors (#96), an even number. Pair them arbitrarily. By CRT and Dirichlet's theorem, for each pair choose a different prime p>n with p=1 mod n and p=5 mod8. Assign p to both vertices of that pair and to no others. All other abstract valuations are zero. Then every p-support has cardinality two, the norm residue-degree condition holds with all degrees one, every factor has the required mod-8 class (5 or 1), and the total product is a square. For such split p the only eligible relative degree L is 1, so (1) is just 4<=n for two factors. All (2) constraints are vacuous; the p-free unit character restrictions of #231 at primes dividing n also hold since p=1 mod n. If 3 does not divide n, the empty support assignment has the required mod-8 classes.

This is an abstract model of the listed necessary constraints, NOT an assertion that these integers are actual cyclotomic norms or match their sizes. In particular it is not a counterexample to Yamamura. It rigorously identifies the missing mathematical information: a property of the actual harmonic evaluations which excludes the split-prime support assignments (or constructs a nonresidue unit or odd valuation independently). #181 supplies genuine hard-quarter odd/odd cancellations with square total local units, and #238 shows that an auxiliary private prime need not divide any actual factor. Therefore neither a universal split-prime isolation assumption nor automatic seed transfer can fill the gap.

## Verification / handoff

Python 3.13.5, SymPy 1.14.0 exact local run of the companion script: all three strict order/capacity examples, individual constraints over all admissible divisors, coefficient-by-coefficient Euler identities in both regimes, and direct small-prime gcd control passed. 1.38 s, peak 129760 KiB. No range-expansion or new nonsquare degree is claimed. Replay:
    python3 Yamamura/Research/check_weighted_incomplete_fiber_capacity.py

Lean 4.36.0 now contains `Yamamura.Research.WeightedIncompleteFiberCapacity`: kernel-reduced exact strict hard-quarter seed scale, weighted capacity comparisons, control-prime comparisons, and replay dimensions. The finite-field order/relative-degree lemma, disjointness of Frobenius orbits, weighted incomplete-block multiplicity sum, parity obstruction, and split-prime obstruction model remain unformalized. Local verification: PASS exact Python/SymPy checker (three strict order/capacity examples, individual constraints, coefficient identities, direct small-prime gcd); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: finite-field order/relative-degree lemma and the disjointness of the y-orbits across conductors; then sum multiplicities of disjoint irreducible factors in the #76 / incomplete-block transforms. Next commands after obtaining a checkout:
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining mathematical obligation: for every hard-quarter odd square, prove actual nonsquare discriminant (or produce a suitable odd permutation), not merely feasibility of an auxiliary support model. No Target, Result, graph, route or verification infrastructure changes; candidate only.
