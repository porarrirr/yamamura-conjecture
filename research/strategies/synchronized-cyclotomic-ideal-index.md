# Synchronized maximal-real ideal collision index for actual prime-square norms

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7548421925), #235/#253/#262/#268/#270/#275/#301/#305/#307/#311/#312/#318/#322/#325/#328/#337/#339/#340/#341/#345/#346/#348. Metadata checked through #354. Primary role: mathematical research. Candidate, not a universal proof.

## Statement

Let q be an odd prime, n=q², L=lcm(1,...,n), A(X)=L(1+sum_(j=1)^n X^j/j). Let z be a primitive q²-th root, K=Q(z), E=Q(z+z^-1), and O_E its ring of integers. Put B(t+t^-1)=A(t)A(t^-1) (the integral symmetric Laurent representation of #341).
For a=1,...,(q-1)/2 define
```
u=A(z^(qa)), ui=A(z^(-qa)), v=A(z), vi=A(z^-1)
C_a=(u-v)(u-vi)(ui-v)(ui-vi)
H_a=u ui-v vi
I_a=(C_a,H_a) O_E
I = product_a N_(E/Q)(I_a), with the q-primary part removed.
```
Here ideal norm denotes the positive lattice index. Both C_a and H_a are fixed by complex conjugation, hence integral in E. The complex and real critical values are distinct across conductors by the integral interpolation argument of #270/#341. For clarity, at a nonidentity nth root w the real part of F_n(w) is 1+integral_0^1 (1-t^n)(c-t)/(1-2tc+t²) dt, c=Re(w); its derivative in c is strictly positive. This separates different real coordinates. The monotonicity of the conjugate product follows from the double-integral identity in #341, so H_a is nonzero as well. Thus all ideal norms are finite positive integers.

Write U=Res(Phi_q,A), V=Res(Phi_(q²),A), and J,K0 for the prime-to-q parts of the absolute ordinary complex cross resultant and raw real-product cross resultant respectively. Then
1. I divides gcd(J,K0).
2. For every rational prime p≠q, with f=ord modulo sign of p at q and g=ord modulo sign at q²,
   v_p(I) >= min(g v_p(U), f v_p(V)).
3. Under UV square, let D=sf(U)=sf(V). For every p|D the lift filter of #253/#305 gives B_p=ord_q(p)=ord_(q²)(p), odd; the norms are q-units. Then product_(p|D) p^B_p divides I. This replaces the rational GCD in #341 by a synchronized ideal norm. No density or analytic assumption enters this divisibility.

## Proof

The Galois group of E is (Z/q²Z)^*/{±1}. Every ordered pair of a lower real coordinate and an upper real coordinate occurs exactly once among the conjugates of the pairs indexed by a. Indeed the upper real coordinate has trivial stabilizer in Gal(E/Q); after moving it to z+z^-1, its paired lower coordinate has one of (q-1)/2 possible values. The products of the absolute field norms of C_a and H_a are therefore the absolute ordinary complex and real-product cross resultants, respectively. For C_a, each ordered real pair contributes precisely its four ordered complex pairs. Since each ideal I_a contains both principal ideals (C_a) and (H_a), its norm divides both principal ideal norms. Multiplying proves 1.

Fix p≠q and embed the roots into an unramified p-adic splitting field; normalize v_p(p)=1. For one pair write A-values valuations a1,a2,b1,b2 (nonnegative integers). For the four complex differences, the ultrametric inequality yields
```
v_p(C_a) >= sum_(i,j) min(ai,bj) >= min(a1+a2,b1+b2).
v_p(H_a) >= min(a1+a2,b1+b2).
```
The second inequality in the first line follows from sum_j min(x,bj)>=min(x,sum_j bj), and the same inequality again over i. The valuation of the sum ideal is the minimum of the two principal valuations, so it dominates the displayed bound. The two totals are the valuations of the actual real products B at the paired roots, not auxiliary polynomial values.

Sum over conjugate pairs; equivalently sum over primes in E with their residue-degree multiplicities. Since p≠q the extension is unramified. Group the lower and upper real roots into Frobenius orbits of lengths f,g, respectively. If their constant real-product valuations are x_i,y_j, the sum of pairwise minima is fg sum_(i,j) min(x_i,y_j) >= fg min(sum_i x_i,sum_j y_j). But v_p(U)=f sum_i x_i and v_p(V)=g sum_j y_j. This proves 2. At q, A modulo q is a nonzero monomial L/q² X^(q²); hence q divides neither U nor V. For p|D, both valuations are odd, so ordinary cyclotomic residue degree is odd. The lift filter equates the two ordinary degrees, hence their real degrees as well (an odd cyclic group contains no -1). Assertion 2 gives v_p(I)>=B_p and proves 3.

At primes of the band-one stripping factor M_n of #341 (p≠q, floor(n/p^e)=1 for the largest p^e<=n), A modulo p is a nonzero monomial with exponent p^e. All cross differences are units because the p-power map is injective on the roots of order prime to p. Thus p does not divide I or J. At p≠q the cubic denominators of #341 and #275 are units, since different roots/real coordinates remain distinct. Consequently I also divides the GCD with the stripped real and prime-to-q cubic indices of those constructions. No unknown factor is stripped.

## Joint cut with #340 and #301

Use the exact coefficient contents C_(d,ell) of #340, and write G_q=product_(ell odd prime dividing q-1) gcd(C_(q,ell), C_(q²,ell)). Split D=D_split D_ns by whether B_p=1 or >1. Then D_split divides I; D_ns divides gcd(I,G_q). More sharply, weighted support at every prime is bounded by the local valuation of I, not by the independent rational indices. For every hypothetical square with D>1, under the RH/Dirichlet GRH hypotheses of #301 its large common log mass lower bound c1 q-O(q^(2/3) tau(q-1) log q)-O(1), c1=0.292162488880..., must fit inside log of the squarefree large-prime part of I (or the weighted bound with the #340 restrictions). This is an improved exact global sufficient cut; no uniform estimate at the O(q) scale is proved.

## Strict fixed-target evidence

At a completely split p>q² the ideal norm I is divisible by p iff at least one ordered real pair has equal real products and at least one of its four oriented complex pairs has equal values. The checker directly evaluates F_n, constant 1, at the actual roots, using modular inverses of all denominators. It reproduces seven #341 rows and independently tests synchronization. In particular:

| q | p | ordinary complex pairs | real pairs | synchronized oriented pairs | zeros |
|---|---|---|---|---|---|
|29|10093|4|1|0|0|
|29|33641|1|1|0|0|

Both primes divide gcd(J,K0), but neither divides I. The second p>q³ is in the shallow-lift complete splitting region (#336). These are strictly new exclusions of candidate common support over the rational intersection, not observed actual odd/odd norm collisions and not new degree coverage. The two pairs of ordinary/real congruences were already recorded by #341; credit that evidence. At q=3,5,7 exact ideal-lattice indices using full cyclotomic integer basis, multiplication matrices and Hermite normal form yield prime-to-q I=1. The independent raw rational GCD is also 1 in these small examples.

## Limits and handoff

D=1 is not excluded; neither is arbitrary large common support. The fixed actual harmonic coefficients and constant term enter both exact indices and all strict controls; the abstract inequality alone would hold for other polynomials with distinct values. No universal proof, no resolution of #310/#312 spectral barrier, no new finite coverage. The fixed target, Result, graph, route, STATUS, verifier and workflow are unchanged. No claim of priority beyond checked PR material.

Local standalone Python 3/SymPy exact replay passed seven finite-field rows and three exact ideal-lattice controls. Initial unoptimized HNF timed out; using gcd of the two nonzero principal ideal determinants as a known multiple of the lattice index for modular HNF resolved that. Lean 4.36.0 now compiles `Yamamura.Research.SynchronizedNormIndex` with no `sorry`: kernel-checked four-way minimum inequalities, synchronized pair bounds, exact q=29 hard prime-square dimensions, and replay dimensions. Ideal sums and norms, Galois orbit synchronization, q-stripping, unramified orbit valuations, modular HNF lattice indices, actual resultant divisibility, nonsplit content intersections, and split-sector bounds remain unformalized. Local verification: PASS Python/SymPy checker (7 finite-field rows including q=29,p=10093,33641 strict exclusions and q=3,5,7 exact ideal-lattice controls); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully.

First formal goal: compile the elementary core, then the norm of ideal sums and Galois orbit count. First mathematical goal: prove a uniform height/support bound for I or exclude its residual primes using fixed harmonic coefficients, and separately eliminate D=1.

Replay:
    python3 Yamamura/Research/check_synchronized_norm_index.py
    lake exe cache get
    lake env lean Yamamura/Research/SynchronizedNormIndex.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Concurrent review after opening (through #363)

PRs #356, #358–#361 and #363 independently derive the same synchronized ideal construction (some give additional trace identities). #362 derives a stronger exact common-support content extraction. Credit these overlapping results; this PR is an independent reproduction, not a claim of mathematical novelty relative to them. The distinct verification delta over #363 is the modular HNF implementation passing exact q=5 and q=7 lattice calculations in addition to q=3, plus the q=29,p=10093 synchronized exclusion. Under the lift filter, since norm valuations are positive multiples of the odd B_p, assertion 2 actually gives v_p(I)>=B_p² for p|D; credit #359 for explicitly noting this improvement. No universal residual-mass bound or elimination of D=1 follows. Integration should prefer the strongest compatible theorem rather than merging duplicate modules.

## Lean verification status

`Yamamura.Research.SynchronizedNormIndex` now compiles under Lean 4.36 and is kernel-checked: the four-min valuation inequality and the synchronized pair bound transporting componentwise min bounds to the joint minimum. Registered as graph node `synchronized-norm-input`. Ideal norm valuation, orbit enumeration, and the all-depth weighted bound `v_p(I) ≥ min(g v_p(U), f v_p(V))` remain unformalized.
