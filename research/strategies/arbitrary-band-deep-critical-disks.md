# Isolate deep critical disks in arbitrary prime-power bands

Refs #1 (target, exploration), #117/#143/#151/#202/#227/#228/#230,
#231–#252, particularly #236/#237/#242/#243 (good primes and first-exponent
clusters), #248/#249 (singular valuation and trace approaches).
Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542141949.
Primary role: mathematical research. Candidate prose theorem, not a Lean
declaration. No new finite-degree coverage is claimed.

## 1. Geometric extraction at every odd prime, including ramification

Write F=1+sum_{j=1}^n X^j/j, D=F'=sum_{j=0}^{n-1} X^j, n>1, and
assume F separable (the known nonvanishing of the critical values, #151).
Work with v(p)=1 in an algebraic closure of Q_p for an odd prime p.
Let a=v(n), delta=1/(p-2), and let z run over the nonidentity n-th roots
of unity. Put A_z=F''(z)/2=n/(2z(z-1)), b_z=v(A_z), and
rho_z=b_z+delta. In particular 0<=b_z<=a: A_z is an evaluation of
the integral polynomial D'/2 and z is a unit.

**Claim A.** If v(F(z))>3b_z+2delta, then the open disk
v(X-z)>rho_z contains exactly two roots of F, whose splitting over
Q_p(z) is exactly the quadratic class of -F(z)/A_z (the split case
is allowed). The disks for distinct qualifying z are disjoint. Their
union of roots is stable under the local absolute Galois group, without
assuming p does not divide n, a squarefree leading harmonic polynomial,
or a bound on the leading exponent.

Proof. In F(z+T)=F(z)+A_z T^2+sum_{j>=3} A_j T^j, the linear
term vanishes and j A_j is a coefficient of D(z+T). Thus
v(A_j)>=-v_p(j). For j>=3, (j-2)delta>=v_p(j). Indeed if
v_p(j)=k>=1 then j>=p^k and p^k-2>=k(p-2) by induction; for k=0
the bound is immediate. For v(T)>rho_z, every j>=3 has
v(A_j T^j)>b_z+2v(T). Hence every root in the disk must have
v(T)=(v(F(z))-b_z)/2>rho_z.

Choose u_z with u_z^2=-F(z)/A_z, in a quadratic extension of
Q_p(z) at most. Substitute T=u_z Y and divide by A_z u_z^2.
The resulting polynomial has integral coefficients and reduction
Y^2-1. Hensel's lemma in the finite complete field Q_p(z,u_z)
gives a unique root near each of +1 and -1. These are exactly the
two roots in the open disk: any such root has v(T)=v(u_z), and
reduces after rescaling to one of the two simple residual roots.
Uniqueness holds also over further finite extensions by Hensel
uniqueness. The involution u_z -> -u_z exchanges the two roots,
by the labeling by residue of T/u_z. Therefore the field assertion
is exact, including nonsplit unramified quadratic classes.

Distinct n-th roots of unity satisfy v(z-w)<=1/(p-1)<delta:
if their ratio has nontrivial prime-to-p order then its reduction
is nonidentity; otherwise it has order p^j and the cyclotomic
uniformizer formula gives valuation 1/(p^(j-1)(p-1)).
Consequently the disks are disjoint. All inequalities are invariant
under the local Galois action. No assertion is made that a flip
on a single disk acts trivially on the remaining roots.

Let C be the set of qualifying z. Label its two roots by the residues
+1,-1 relative to u_z as above. The sign character on the extracted
set is exactly the quadratic character of

    S = product_{z in C} (-F(z)/A_z) in Q_p^*.

Indeed choose a square root u_z for each z; an element g sends
u_z to +/-u_{g z}. Its sign on the 2-element block is the same
relative sign by Hensel uniqueness, and permuting entire 2-element
blocks has even sign. Multiplying the relative signs gives precisely
g(product u_z)/(product u_z). This proves the sign assertion even
when centers themselves are ramified. In particular, one odd local
block character is NOT by itself a witness for the whole polynomial.

## 2. Exact low-precision character of the complementary roots

Let epsilon=(-1)^(n(n-1)/2). The ordinary discriminant identity
disc(F)=epsilon*n*product_{z != 1} F(z) follows from the monic
derivative and leading coefficient 1/n. By the Vandermonde sign
identity (#117), and multiplicativity of signs on invariant subsets,
the character on the complementary roots is represented by

    T = epsilon*n * product_{z not in C, z != 1} F(z)
                  * product_{z in C} (-A_z).

This is exact, not an assertion that the complement is even.
In particular the actual full discriminant is locally square iff
[S]=[T] in Q_p^*/Q_p^{*2}. Unlike the individual deep critical values,
[T] requires only bounded p-adic precision independent of their depth.

To make the precision statement exact, let e=floor(log_p n),
Q=p^e F in Z_p[X], and M=e+3a+floor(2delta)+1. Work in the
finite cyclotomic field containing the centers. From Q modulo p^M
one determines C: its threshold e+3b_z+2delta is strictly below M.
For every center outside C, any coefficientwise congruent polynomial
Q0 in Z_p[X] gives Q0(z)/Q(z) in 1+maximal ideal, since
v(Q(z))<=e+3b_z+2delta<M. The product of these ratios belongs to
Q_p and is congruent to 1 modulo its maximal ideal, hence is a
square (p odd). Thus replacing the outside critical values by
p^(-e)Q0(z) leaves [T] unchanged. The A_z are fixed by the
derivative formula, independent of Q0. This argument works for
ramified n-th roots too; it does not silently replace their
fractional valuations by integers.

For p not dividing n all centers are unramified, A_z is a unit,
and b_z=0. For p>=5 the extracted centers are precisely those
with v(F(z))>=1; for p=3 the threshold is v(F(z))>=3.
The complementary squareclass needs only Q modulo p^(e+1) for
p>=5, or p^(e+3) for p=3. In particular this does not require
the leading harmonic polynomial to be squarefree.

## 3. A direct deformation theorem for the remaining permutation action

Assume p does not divide n. Let c be an element of a finite local
extension with v(c)>2delta and F+c separable. Then the entire
permutation action on the complementary roots of F is canonically
isomorphic, after restriction to the absolute Galois group of the
field containing c, to the complementary action for F+c. This is
stronger than equality of discriminant valuations: the actual
root sets are equivariantly matched.

Proof. For an integral complementary root r, v(D(r))=d<=delta.
Indeed the nonidentity n-th roots have distinct reductions, and
the derivative product shows that v(D(r))>delta would put r in
one of the deep disks. The Taylor coefficient of T^j at r has
valuation >=-v_p(j); hence for v(t)>delta, the linear term has
strictly smaller valuation than all terms of degree >=2, using
(j-2)delta>=v_p(j) for j>=2 (the j=2 case is zero).
Set t0=-c/D(r), so v(t0)=v(c)-d>delta. Substitute T=t0 Y in
F(r+T)+c and divide by c. The reduction is 1-Y; Hensel gives
a unique root in the disk, with Y congruent to 1. Any root in
the disk must have v(T)=v(t0) by linear dominance, so uniqueness
is exact. Also v(D(r+T))=d since the integral derivative polynomial
changes by valuation at least v(T)>delta.

For a nonintegral root r, v(r)<0 and d=(n-1)v(r). The coefficient
bound is v(A_j(r)) >= (n-j)v(r)-v_p(j), since jA_j(r) comes
from the integral degree-(n-1) derivative. The difference between
the valuation bound on the j-th term and that on the linear
term is (j-1)(v(T)-v(r))-v_p(j)>0 whenever v(T)>delta.
Thus the same rescaling and Hensel argument applies; the new root
has the same negative valuation and is again complementary.
Distinct complementary roots have disjoint such disks by linear
dominance, and the deep disks do not meet them. The inverse map
is the identical construction with -c and F+c. The critical
set C is unchanged since v(c)>2delta (and separability avoids
zero critical values). Hensel uniqueness proves equivariance.
The proof uses only the derivative coefficient bound, not the
number, separability, or shape of leading harmonic roots.

**Odd-degree deformation with no deep inertia.** Choose pi^p=p,
K=Q_p(pi) (Eisenstein, totally ramified of odd degree p).
For p>=5 set c=pi^4, and for p=3 set c=pi^8.
Then 2delta<v(c)<h, where h=1 for p>=5 and h=3 for p=3.
The original critical values have integer valuations because
p does not divide n. Thus F+c is separable (v(c) is nonintegral);
every deep value now has valuation exactly v(c), even in the
normalized valuation of K. In the maximal unramified extension
of K, its ratio - (F(z)+c)/A_z is a square: c is a square,
A_z and -1 are units, and (F(z)+c)/c is congruent to 1.
So the extracted roots have trivial inertia there. The original
complementary inertia sign, restricted to K, is unchanged by the
equivariant matching. Since the inertia subgroup for K has odd
index p, restriction cannot kill a nontrivial quadratic character.
This gives a geometric realization of the complement as the
entire inertia sign of the deformed polynomial over K. It avoids
having to analyze a potentially complicated collection of
higher-exponent wild clusters individually.

Concretely, for p not dividing n the sign of a tame generator
on the complement is (-1)^(sum_{z not in C} v(F(z))), and on
the deep roots it is (-1)^(sum_{z in C} v(F(z))).
Here sums are over geometric nonidentity centers, with residue
degrees counted, and wild inertia is a p-group so has even sign.
These parity formulas follow from the exact character above
and the odd-prime quadratic ramification criterion. They agree
with the known first-exponent formulas; the new point is the
actual equivariant decomposition and stability, valid for
arbitrary exponent and repeated harmonic roots. The deformation
statement is not claimed for p dividing n; Claims A and the
complementary squareclass precision theorem still apply there.

## 4. Consequences and limits for the hard square branch

For n=s^2 in the third dyadic quarter the sign is trivial globally
if and only if the rational discriminant is square, by #117.
Under that hypothetical square, at *every* odd p the independently
extracted quadratic character must equal the complementary one.
The exact condition [S]=[T] accounts for cancellation rather than
assuming private or primitive primes imply nonsquareness. One
sufficient local obstruction is a nontrivial inertia character
on the deep roots with trivial complement (or conversely). At
p not dividing n it can be tested by the bounded-precision
complement and exact depths of the extracted centers, even
when the leading band is high or repeated. This removes the
geometric restriction e=1 / squarefree H_m from the local
decomposition, not the arithmetic prime-existence obstruction.

No universal witness is proved. Neither the decomposition nor
the precision bound proves that some p has [S]!=[T] for each
remaining square degree. The global sign condition is equivalent
to the original problem if no additional arithmetic input is
supplied, so it must not be advertised as a proof or as an
elimination of #228's exceptional set. Fixed-prime and auxiliary
seed approaches remain obstructed by the cited earlier PRs.
The next mathematical obligation is a uniform arithmetic
mechanism forcing mismatch, or proving a complementary
character nontrivial when all deep contributions cancel.

## 5. Exact controls and handoff

Run python3 Yamamura/Research/check_deep_critical_disks.py.
Local Python 3 exact arithmetic replay passed: n=49,
p=88725463 (known hard-quarter good-prime control from #237),
n=875,p=11,e=2, and n=7533,p=13,e=3 have positive-depth
critical value exactly 1 at the listed lifted center. The last
two are odd nonsquare degrees used solely to exercise higher
exponents, not newly solved hard-square degrees. The script
also checks 79,984 finite instances of the coefficient inequality
and eight deformation thresholds. These are arithmetic controls,
not a computation of the splitting fields or a proof of the
general p-adic assertions. Fresh checkout replay not run.

Lean 4.36.0 now contains `Yamamura.Research.DeepCriticalDisks`: kernel-reduced exact parameters of the two higher-exponent controls, hard-square scale at `n=49`, and replay dimensions. The Taylor coefficient valuation bound, strict dominance, rescaled Hensel uniqueness, equivariant complementary deformation, odd-degree restriction, and character/precision bridges remain unformalized. Local verification: PASS exact Python checker (three modular critical-depth controls, 79,984 coefficient-bound checks, eight deformation thresholds); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No change to Target, Result, proof graph, active route, or verification infrastructure. First remaining formal goal: Taylor coefficient valuation bound
v(j A_j)>=0 at integral r and strict dominance for
v(T)>b_z+delta; then rescaled Hensel uniqueness, equivariance,
odd-degree restriction, and character/precision connections.
Next commands on a Lean 4.36.0 checkout:
python3 Yamamura/Research/check_deep_critical_disks.py;
lake exe cache get;
python3 -m unittest discover -s tests;
python3 scripts/verify.py.
