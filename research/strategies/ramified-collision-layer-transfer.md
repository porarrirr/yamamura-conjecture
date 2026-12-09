# Ramified cyclotomic layers and the 7^6 collision

Refs #1 (target, exploration), #40/#45 (ramified transfer), #70 (finite
disjoint support), #73 (counterexample to global disjoint support).
Primary role: mathematical research; finite-field inverse cancellation is Lean verified, while strict coefficient congruence and layer transfer are not. No target, graph, or active route edits.

## Claim: each wild cyclotomic layer is locally square

Let p be odd, m>=1 odd, p∤m, a>=1, N=m p^a,
h=floor(log_p m), and A=p^(h+a)F_N. Put
B=p^h sum_(k=1)^m X^k/k + [a=1]p^(h+1), exactly as in #40.
Assume v_p(B(eta))<=h+1 for each eta^m=1.
For each d|m and 0<=j<=a let
U_d=Res(Phi_d,B), C_(d,j)=Res(Phi_(d p^j),A).
With e_j=phi(p^j) (including e_0=1),
\[
 C_{d,j}/U_d^{e_j}\ \in\ 1+p\mathbb Z_p.
\]
Thus the valuation is e_j times the tame seed valuation, the leading
unit equals the tame leading unit raised to e_j modulo p, and for
j>=1 the factor is a square in Q_p. This last statement holds for the
unscaled F_N norm too, because deg(Phi_(d p^j)) is even.

Proof candidate: #40's strict comparison can be applied before the
factors are multiplied. Write a primitive d p^j-th root as omega xi
where omega has exact order d and xi exact order p^j. Then
A(omega xi)−B(omega^(p^a)) has valuation >h+1. For completeness,
only the coefficient layer at valuation h+1 needs inspection:
its residue is the product of a finite logarithm
sum_(r=1)^(p−1) beta^r/r and a geometric sum
sum_(l=0)^(m−1) beta^(p l), where
beta=bar(omega)^(p^(a−1)). The geometric sum vanishes for omega≠1;
for omega=1, the finite logarithm is zero by pairing r and p−r.
Divide by B(omega^(p^a)) and take the product for fixed exact d,j.
Raising to p^a permutes primitive d-th roots, and for each there are
precisely e_j choices of xi. The rational quotient reduces to 1 in
the splitting field, hence is 1 modulo p already in Q_p. For j>=1,
e_j is even and every unit congruent to 1 mod p is a square. This
refines the aggregate transfer without strengthening its hypotheses.

## Independent replay and a distinct infinite family

Take m=7^6=117649 and p=1411789, where w=531441 has order m mod p.
Independent decimation-in-time transform and direct BigInt Horner
for F_m reproduce #73: exactly two positive-valuation roots, in
exact layers 7^5 and 7^6 with valuation 1 each. The resultant's
valuation is 2; the discriminant's normalized residue 249865 is a
quadratic nonresidue. The individual normalized layer residues are
1088394 (7^5) and 1112529 (7^6). This refutes extending the coprimality
observations of #70 to all odd prime powers, not Yamamura.

For a>=1 the seed is **not F_m**, even at a=1: it is
H_m(X)=sum X^k/k (plus p when a=1). Subtracting 1 from every
F_m residue gives no zero anywhere, including at 1. Its nonidentity
norm is 684989 modulo p and m times this norm is 531163, a quadratic
nonresidue. Consequently:

* For every a>=1, all normalized cyclotomic layers of A are units
  at p: the two singular factors at a=0 both disappear.
* With N=m p^a, the p-adic valuation of disc(F_N) is
  a-a(N-1), of parity a, and its normalized unit is always 531163.
  Indeed the resultant has valuation zero and retains the base
  residue, as Frobenius fixes F_p and the factor over the tame
  identity has multiplicity p^a−1. Here N=1 mod 4.
* Therefore all a>=1 are nonsquare at p: for odd a by valuation,
  for even a by the unit. In particular the infinitely many square
  degrees 7^6*(1411789)^(2k), k>=1, have a nonsquare discriminant by
  one fixed prime. This applies the #40 framework to a new seed;
  it does not imply broader coverage of arbitrary square degrees.

## Replay and verification boundaries

Replay: node Yamamura/Research/ramified_collision_layer_transfer.js.

Hosted V8: independent exact integer transform of all 117649
values for each seed using the constant shift, eleven direct
F_m Horner controls plus both singular p² lifts, and 17 exact
Bareiss layer determinant controls on four small ramified degrees.
Two of the determinant controls had positive valuations.
Number multiplications/sums in the transform are exact because
7*p^2<2^53; p² Horner is BigInt. Primality of the specific p is
checked by trial division. No Lean, cache, standard unit tests or
repository verifier run. The inverse-cancellation ingredient of #40 is kernel-checked in `Yamamura.Research.HarmonicFiniteField`. First remaining formal goal: strict coefficient
comparison of #40, then restrict the root product to exact-order
fibers. Next: lake exe cache get; python3 -m unittest discover -s tests;
python3 scripts/verify.py.

The open pointwise obstruction remains an odd valuation not canceled
at another layer, or an independent nonresidue criterion when
cancellation occurs. #73 itself shows why uniform pairwise disjoint
support is no longer a viable route.
