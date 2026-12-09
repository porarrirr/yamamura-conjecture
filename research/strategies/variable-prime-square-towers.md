# Variable-prime square towers and a prime-square obstruction

Refs #1; exploration, primary role mathematical research. Complements #2
(unit criterion), #8 (fixed finite set obstruction for general squares),
and #10 (singular large-prime clusters). Candidate; the generic Frobenius resultant compression and residue nonsquare obstruction are Lean verified, but the square-tower theorem is not.
Target, graph and active route unchanged.

## 1. Uniform exponent towers and prime density

For an odd square integer m>=9 define H_m=sum_{j=1}^m X^j/j,
G_m=sum_{j=0}^{m-1} X^j, L=lcm(1,...,m), B_m=Res(G_m,L H_m),
C_m=L H_m(1). These are integers. B_m>0: for z on the unit circle,
H_m(z)/z=1+z/2+...+z^(m-1)/m does not vanish. Indeed multiplication
by (1-z) would give
1=sum_{j=1}^{m-1}(1/j-1/(j+1))z^j+z^m/m, a convex combination
of unit complex numbers. Equality in the triangle inequality forces
z=1 (coefficient of z positive), where H_m(1)>0. Pair conjugate roots
of G_m to get B_m>0.

**Theorem candidate.** For every prime p>m with p not dividing B_m C_m
and every integer k>=1, the discriminant of F_{m p^(2k)} is a nonsquare
in Q_p iff B_m is a quadratic nonresidue mod p. Consequently, if B_m
is not a square in Z, exactly half of primes p (in natural relative
density) satisfy this criterion, and each such p proves an entire
infinite tower of square degrees. If B_m is a square the nonsingular
base-prime criterion cannot work for any p>m outside the finite set.

Proof. Put a=2k, q=p^a, n=mq. Since p>m, q is the largest p-power <=n.
In Z_(p)[X], A=q F_n reduces to H_m(X)^q by the Frobenius map.
Also G_n reduces to (X-1)^(q-1) G_m^q. Multiplicativity of the
resultant, including for repeated roots, gives
R=Res(G_n,A) == H_m(1)^(q(q-1)) Res(G_m,H_m)^(q^2) mod p.
The generic finite-field factorization and resultant compression behind this
identity are kernel-checked in `Yamamura.Research.SquareTowerLocalWitness`;
the exact nonzero-unit square-tower instantiation is not yet formalized.
This equals X_m=Res(G_m,H_m) mod p when H_m(1) is a unit, by
Frobenius and Fermat. Hence R is a unit. Since n is an odd square,
disc(F_n)= n q^(-(n-1)) R; the rational multiplier is a square.
Thus its local square class equals the unit residue X_m, which is
B_m divided by L^(m-1), a nonzero square modulo p. The local
unit criterion is Hensel's lemma. This proves the iff. If B_m
is not square, the quadratic character of its positive squarefree
part is a nonprincipal Dirichlet character (quadratic reciprocity),
with half the reduced residue classes in its kernel and half
outside. The prime number theorem in arithmetic progressions gives
relative density 1/2, discarding finitely many exceptional primes.
This is a density theorem about a sufficient witness, not a claim
that the other half of primes gives counterexamples.

Concrete m=9: B_9=306236856729921117043081411, C_9=7129, L=2520.
B_9 mod 8=3, so B_9 is not square. Euler's criterion gives nine
explicit primes p=11,17,23,31,41,43,47,53,59. For each, all
n=9 p^(2k), k>=1, are settled by the p-adic unit test.
p=13,19,29,61 are negative controls: the unit is a square at p,
not necessarily globally. The exact integer resultant is nonsquare
also for m=25,49,81,121 (integer isqrt tests), so the density
theorem applies to each of these four additional square bases.

For any fixed eligible p, infinitely many k in its tower lie in
the third dyadic quarter (the difficult range for square n).
Indeed log_2(n)=log_2(m)+2k log_2(p) is equidistributed mod 1
by irrational rotation (2^r=p^s impossible for positive integers
r,s). The third-quarter interval in logarithmic coordinates is
[log_2(3/2),log_2(7/4)), so its natural density among k is
log_2(7/6)>0. These cases are not covered by the dyadic witness.

The published containment A_n <= Gal(F_n) is the external dependency
needed to turn nonsquare discriminants into instances of the target.
See Cullinan--Gajek-Leonard, INTEGERS 25 (2025), #A39, equations
(2),(6) and Theorem 3, https://math.colgate.edu/~integers/z39/z39.pdf.
The density and all-exponent conclusion above are an application
of the compressed local formula in draft #2, not a new general
resultant formula.

## 2. Stronger obstruction: infinitely many prime squares evade every fixed S

**Theorem candidate.** For every finite set S of rational primes,
there exist infinitely many primes r such that the discriminant
of F_{r^2} is a nonzero square in every Q_l for l in S AND in Q_r.
The discriminant is positive. Thus even restricting to prime-square
degrees and allowing their base prime in addition to a fixed prime
set cannot prove the conjecture.

Proof. Enlarge S by 2. Put
M=lcm(8, {l: l in S odd}, {l^j-1: l in S odd, 1<=j<=l-1}).
For every sufficiently large e, the interval
[sqrt((3/2)2^e), sqrt((7/4)2^e)) contains a prime r==1 mod M.
This follows from the prime number theorem in the fixed progression
1 mod M: the difference of the counting functions is asymptotic
to a positive constant times 2^(e/2)/e. Take r larger than S and
n=r^2. Then n==1 mod M and n lies in the third dyadic quarter.

At an odd l in S, let q be the largest l-power <=n, h=floor(n/q),
and H=sum_{j=1}^h X^j/j in F_l[X]. Then 1<=h<=l-1,
and A=q F_n reduces to H^q. Every root alpha of H over the
algebraic closure lies in F_(l^j) for some j<=h, even with
multiplicity. If alpha=0 then G_n(alpha)=1. If alpha=1 then
G_n(alpha)=n=1 mod l. Otherwise alpha^(l^j-1)=1 and
n==1 mod l^j-1, so G_n(alpha)=1. By resultant reciprocity (sign
positive because n-1 even), Res(G_n,H)=lc(H)^(n-1), a nonzero
square. Raising to q preserves that property. Because n and
q^(n-1) are rational squares, Hensel gives a local square.

At r itself, q=r^2=n, so q F_n reduces to X^n. The resultant
with monic G_n is 1 modulo r (G_n(0)=1 and n-1 even), so
disc(F_n) is a square in Q_r as well.

For the dyadic place, here is the needed part of #8's candidate
proof directly. Let Q=2^e and 3Q/2<=n<7Q/4, e>=3. In the cyclic
quotient (Z/8)[X]/(X^n-1), let T be multiplication by X. Then
det(T)=1 and
QF_n(T)=T^Q(I+2U+4V) mod 8,
where U=T^(-Q/2)+3T^(Q/2), and V is the sum of three nonidentity
shifts T^(jQ/4-Q) for j=1,3,5. All individual shifts have zero
trace; the order-2 principal minors of U sum to -3n mod 2:
each single shift has no two-cycle since Q<n, and the opposite
shifts give n unordered pairs. The column expansion hence gives
det(I+2U+4V)=1-12n=5 mod 8 (n odd). On the factor X-1,
QF_n(1)=1+2+6+3*4=5 mod 8. Multiplicativity for
X^n-1=(X-1)G_n shows Res(G_n,QF_n)=5/5=1 mod 8.
Since n is an odd square, this is a unit square in Q_2 and so
is the discriminant. Positivity follows by conjugate pairing
and the unit resultant at r, which guarantees nonvanishing.

This sharpens #8: the degrees can be prime squares, not just
arbitrary odd squares. It does not refute Yamamura. The missing
prime must vary with r and differ from r itself.
Concrete example r=29, n=841, locally square at 2,3,5,7,11,13
and 29. Its residues at 3,5,7,11,13 are respectively 1,1,1,5,4,
all nonzero squares. At 19 the normalized resultant is 3, a
nonresidue, so this example is NOT a counterexample to the target.

## 3. Reproduction and remaining work

Run python3 Yamamura/Research/check_square_towers.py.
Python 3.13.5 / SymPy 1.14.0. 55 full-degree modular polynomial
resultants independently matched the compressed formula (including
zero residues and square controls, n<=400 plus n=1089,1521,2601).
Nine explicit nonresidue primes and four square controls for m=9;
five exact integer nonsquare base resultants; compressed direct
quotient calculation for n=841 at odd local primes. Runtime
12.17s, peak RSS 135396 KB for the run before adding the already
separately checked p=19 assertion. No numerical approximations
were used in these checks.

The generic compressed resultant and residue nonsquare obstruction now have
formal declarations, but the route remains open. First remaining substantive
formal obligation: prove Res(G_n,q F_n) mod p = X_m under p>m and nonzero
X_m,Y_m, with a even, then instantiate the unit nonsquare criterion and exact
m=9 certificate; density uses standard PNT in AP as a separate analytic obligation. On Lean checkout: lake exe cache get;
python3 -m unittest discover -s tests; python3 scripts/verify.py.

Remaining core: B_1=1 makes the base prime intrinsically
unhelpful for prime squares; the theorem in section 2 precludes
any fixed additional finite set of primes. The next positive
strategy must supply an n-dependent auxiliary prime for the
prime-square family (or a global obstruction). No general
such bound or global nonsquare argument has been established.
