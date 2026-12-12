# All-depth ramified trace compression at every odd degree prime

Scope #1 comment 7649134034. The harmonic all-depth reduction
itself is already in #705, with a more efficient harmonic-specific
twisted-moment evaluator, and the norm-unit statement is already
in #388/#631. The distinct results here are an alternative
arbitrary-weight proof via odd-degree squareclass descent, the
closed paired identity Hasse formula below, and independent full
trace Gram tests. Degree primes can still have nontrivial Hasse
signs. No fixed target, Result, graph or route change.

Let p be odd, n=p^s m with p∤m, and K the unramified field of
a tame stationary orbit y^m=1. Each wild conductor p^j contributes
L_j=K(t_j), where t_j is primitive of order p^j. The j=0 component
is already a K-line, and it is omitted exactly when y=1. The two
trace coefficients for the j≥1 components in #693/#704 are
A(y t_j) and (1-y t_j) A(y t_j), where A=L_n F_n. The following
applies to any nonzero coefficient a∈L_j, at any depth.

## Exact reduction to at most two K-lines per layer

Write F=K(t_1), e=p−1, m_j=p^(j−1) and t_j^m_j=t_1.
The extension L_j/F is totally ramified of odd degree m_j.
Restriction of squareclasses is an isomorphism: the residue
fields coincide, their units modulo squares are determined by
residues, and normalized valuation is multiplied by the odd m_j.
Norm is its inverse since it takes a scalar to its odd power.
Consequently a is square-equivalent in L_j to N_(L_j/F)(a).

In the F-basis 1,t_j,…,t_j^(m_j−1), the unweighted trace Gram
has the line ⟨m_j⟩ and (m_j−1)/2 hyperbolics. Indeed the traces
of t_j^i vanish unless m_j divides i; then the paired positive
indices sum to m_j. Multiplying by the descended coefficient
and transferring to K preserves hyperbolicity. This leaves
the F/K trace with coefficient b=m_j N_(L_j/F)(a).

Put pi_0=1−t_1. The identity ∏_(i=1)^(p−1)(1−t_1^i)=p
and Wilson's theorem give pi_0^e/(−p)≡1 modulo pi_0. It has
a unique e-th root congruent to 1, by Hensel. Dividing pi_0
by that root gives a uniformizer pi with pi^e=−p and
pi_0/pi≡1. The norm of lambda=1−t_j from L_j to F is pi_0,
from the product over X^m_j−t_1.

Let d=v_lambda(a), with v_lambda(lambda)=1, and
alpha be the nonzero residue of a/lambda^d. The exponent of
b in pi is e(j−1)+d. The angular squareclass of b in the common
residue field is represented by (−1)^(j−1) alpha: the norm of
the angular unit raises its residue to the odd m_j, and
m_j/pi^(e(j−1))=(−1)^(j−1). Therefore b is square-equivalent
in F to u pi^(d mod 2), where u is any K-unit with residue
(−1)^(j−1) alpha (even an arbitrary lift of that squareclass
suffices).

Now compute the trace Gram in 1,pi,…,pi^(e−1). Tr(pi^k)
vanishes for k not divisible by e, since F/K is Kummer with
the e-th roots of unity in K.

* If d is even, the lines are **⟨e u, −p e u⟩**, from the fixed
  indices 0 and e/2. The other indices pair to hyperbolics.
* If d is odd, indices pair by i↔e−1−i with no fixed index.
  The whole form is hyperbolic.

Including the hyperbolics from L_j/F, the exact K-isometry is
those two lines plus (e m_j−2)/2 hyperbolics in the first case,
and e m_j/2 hyperbolics in the second. These counts must be
retained when computing determinant and Hasse signs; an
arbitrary single hyperbolic is not dropped from determinant
bookkeeping. Transfer to Q_p is now needed only on K-lines,
and on hyperbolic planes, whose transfer is hyperbolic of
multiplied rank. Standard odd-place Hilbert-symbol formulae
compute the two signs from the resulting orthogonal sums.

For y≠1 the second harmonic coefficient has the same depth d
and multiplies alpha by 1−y in the residue field. For y=1 it is
lambda times the first: this flips d mod 2 and preserves alpha.
Thus in each identity layer exactly one of the two forms is
hyperbolic, without any bound on v_p(A(1)). For y≠1 the
tame-only line is evaluated directly; all layers are included.

## Uniform determinant simplification at odd-square degrees

Let f=[K:Q_p], E_j=(p−1)m_j and let eta_j be 1 at even depth
and 0 at odd depth. The determinant squareclass of a whole
ramified layer after transfer is exactly

    (−1)^(f E_j/2) p^(f eta_j).

For odd d the layer is hyperbolic. For even d, the unramified
trace of the first line is a rank-f unit form Q, and the second
is −pQ; their product determinant is (−p)^f det(Q)^2.
Multiplying the transferred hyperbolic determinant gives the
displayed expression. In particular **the angular residue has
no effect on the normalized unit of any ramified layer**.

For n an odd square, s=v_p(n) is even and
Σ_(j=1)^s E_j=p^s−1 is a multiple of eight. Therefore the product
of the ramified determinants of each tame orbit has **square
unit part**. For the full discriminant at an odd degree prime,
the only potentially nonsquare unit part comes from the
unramified nonidentity j=0 terms. The known discriminant of the
critical trace algebra is a square in this setting, so the
conclusion applies to its weighted determinant and to the
actual resultant squareclass. No depth bound is used.

For the identity orbit K=Q_p let r be the number of even-depth
layers for A and beta=chi_p(−1). Write
u_j=(−1)^(j−1) alpha_j as an angular squareclass.
The two identity Hasse signs are

    beta^binom(r,2)     ∏_(d_j even) chi_p(u_j),
    beta^binom(s−r,2)   ∏_(d_j odd)  chi_p(u_j).

To see this, a single even-depth layer has sign
beta^(E_j/2)chi_p(u_j), by its two lines and hyperbolics, and an
odd-depth layer has sign +. In crossing two layer determinants,
one obtains beta^(eta_i eta_j + (E_j/2) eta_i + (E_i/2) eta_j).
All E_j/2 have the same parity; the linear cross exponents
cancel the internal beta powers because s is even. For the
second weight parity flips, with unchanged initial alpha.
In particular the product of the two identity signs is
beta^r ∏_j chi_p(alpha_j); when this identity determinant has
even valuation the beta^r drops out. This is a formula for the
identity orbit, not a claim that the other tame orbits have
sign + or that the global signs are independent.

## Stacks over one nonidentity orbit: exact ratio of the two signs

For s even, fix an unramified orbit of degree f and suppose r of
its s ramified layers have even depth. Here use only the j≥1
stack, not its independent j=0 tame line. Put beta=chi_p(−1) and
let chi_K denote the quadratic character of the residue field.
For one weight the stack determinant class is p^(f r), and its
Hasse sign is exactly

    beta^binom(f r,2) (−1)^(r(f−1)) ∏_(d_j even) chi_K(u_j).

Indeed group the surviving unit lines into a single unit form Q
of dimension f r over Q_p; the other lines form −p Q. The unit
form Q has Hasse +1, and epsilon(Q ⊕ (−p)Q) is
beta^binom(f r,2) chi_p(det Q). Each trace unit line contributes
the residue-field trace determinant character (−1)^(f−1), the
factor chi_K(e)=beta^f, and chi_K(u_j). The trace determinant
character is the Frobenius sign of an f-cycle (by the square of
the finite-field Vandermonde). All transferred hyperbolics
together have determinant (−1)^(f r) up to squares, since
Σ E_j=p^s−1 is a multiple of eight. Their cross Hilbert sign is
beta^(f r), canceling the beta^(f r) from the e factors.

For y≠1 the second harmonic weight multiplies all the u_j by
the same residue 1−y and preserves r. Thus the ratio of the
two Hasse signs of its ramified stack is simply

    chi_K(1−y)^r.

In particular opposite signs in a stack with square
determinant require **f even, r odd, chi_K(1−y)=−1**. With
#705's harmonic layer profile, angular order 2 gives r=s even,
and angular order 1 or 3 gives r equal to the scalar-prefix
length. Thus no odd-residue-degree nonidentity ramified stack
with square determinant can supply opposite signs. This is
a sector exclusion, not a two-sign theorem for the whole p:
the j=0 term and stacks whose nonsquare determinants cancel
each other remain. When taking the ratio between whole stacks
their unchanged determinant classes make the cross Hilbert
factors cancel, so these ratios can be combined exactly.

Including the nonidentity j=0 lines gives another useful identity.
Write V for the valuation of the full first determinant, d_y for
v_p(A(y)) on the tame line, and gamma_y=chi_K(1−y). The ratio of
the two full signs at this degree prime is

    (identity sign ratio) · ∏_(y≠1) gamma_y^(r_y + V − d_y).

In fact scaling a degree-f unramified trace line of depth d by
1−y changes its Hasse sign by gamma_y^(d(f−1)) and changes its
determinant by that unit class. The cross Hilbert symbols with
all other lines and stacks supply gamma_y^(V−f d). Unit-unit
symbols are + at odd p, so multiple scaling factors combine
without extra terms. Add r_y from the wild stack. The identity
determinant class is unchanged, because s is even, and the
product of determinant twists on the tame lines is m, a square.
When the full determinant is a local square V is even, so each
exponent in the product reduces to r_y+d_y modulo 2. The formula
does not assert that these remaining angular markers all vanish.
In particular an entire nonidentity orbit (including its tame line)
of odd residue degree cannot have unequal signs if its own
determinant valuation is even: that valuation has parity
f(r_y+d_y), so the exponent r_y+d_y vanishes. A negative full ratio
with a square determinant must therefore come from an even-degree
orbit, cancellation among odd-degree orbit valuations, or a
nonsquare identity fibre that is compensated elsewhere.

For the self-reciprocal even-degree case there is also a closed
marker. If Frobenius to the f/2 power sends y to y^−1, put
Q=p^(f/2), and choose the unique square root z of y in its
odd-order subgroup. Then 1−y=z(z^−1−z);
(z^−1−z)^(Q−1)=−1, and z itself has trivial quadratic
character. Hence gamma_y=(−1)^((Q+1)/2). This rules out this
orbit's relative sign contribution whenever Q≡3 mod 4,
independently of all depths.

## Harmonic consequence: remove any square identity fibre

Use the identity-layer digit theorem of #705 for the unscaled
normalization A_0=p^h F_n and write A=lambda_0 A_0 with
lambda_0=L_n/p^h a p-unit. Let d=v_p(A(1)), let
u=p^(−d)A(1), and put W_j=h+s−2j+1 at y=1. The scalar
layers, with d≤W_j, form an initial segment j≤l. On them
the initial digit alpha_j has class (−1)^d u and the depth
in lambda is even. On the other layers the #705 angular
order is 1. Its identity twisted moment is mQ(T) with
Q'(1)=−1 and T=t_j^(p^(j−1)). Thus the leading term is
lambda_0 m p^W_j (1−T); since (1−T)/lambda^(p^(j−1))
has residue 1, the initial digit is
lambda_0 m (−1)^W_j, and the depth is odd.

Now n is an odd square, so m is a square and s is even.
One obtains the following *individual* Hasse signs on the
whole actual identity fibre, not just their product:

    epsilon_U = (chi_p(u) beta^d)^l,
    epsilon_V = chi_p(lambda_0)^(s−l) beta^((s−l)(l+h+1)).

Indeed the (−1)^(j−1) orientation factors in the scalar prefix
sum to binom(l,2), canceling the first pair-count exponent.
In the angular suffix their exponent sum is
(s−l)l+binom(s−l,2), and all W_j have parity h+1.
The determinant class of the identity fibre is p^l for
both forms. **If the identity fibre is locally square, both
of its Hasse signs are +1 at every depth.** It may therefore
be removed from both forms even in the presence of arbitrary
other ramified or tame contacts; a square determinant causes
no cross Hilbert factor. This is the all-depth extension of
the identity *removal* of #700, as a consequence of #705
and the new closed sign identities. If l is odd, the identity
fibre by itself is not square and its determinant and signs
must still be retained when testing cancellation with other
fibres. There is no claim that l is always even.

## First digit, without taking a norm

Write the coefficient in the integral Eisenstein basis
a=Σ c_i lambda^i, 0≤i<e m_j, with c_i in the unramified field
K. This basis is obtained by reducing the transformed
polynomial modulo the monic Φ_(p^j)(1−X). The values
e m_j v_p(c_i)+i are distinct because their residues modulo
e m_j are the indices. If i is the unique minimizer and
k=v_p(c_i), then d=e m_j k+i. The first digit is
alpha=(−1)^k times the residue of c_i/p^k. Indeed
p/lambda^(e m_j)≡−1: the Eisenstein equation is monic with
constant p and all other nonleading coefficients in p.
This is exact at any depth, with enough local precision
to see the unique minimum.

The full resultant valuation at p is the sum of d times the
unramified degree of each tame orbit, plus the j=0 terms;
the ramified field norm does not multiply d by an extra
ramification index. Unit classes, including even-valuation
cases, follow from the compressed trace form. The L_n scale
must be retained if comparing the actual Hasse pair.

## Checks and limits

The independent checker builds the complete integer trace
Gram using Ramanujan sums, diagonalizes it p-adically, then
compares determinant squareclass, Hasse sign, and exact
valuation with the compressed prediction. It includes 126
deep synthetic weighted Gram comparisons (some depths above
three wild basis lengths, with both parity and orientation),
eight individual actual harmonic branches at n=25,225,441,
270 identity-layer determinant and paired-Hasse controls, 352 harmonic-prefix sign controls, and 16 direct unramified-stack Gram comparisons. A separate all-orbit calculation at n=111²,p=37 gives exact norm valuations 1369 and 1371 for the two weights, normalized determinant square unit in both, and both actual odd-place Hasse signs −1.
The synthetic coefficients are not harmonic counterexamples.
Lean checks odd-power squareclass algebra, the pairing
arithmetic and uniqueness of the Eisenstein index. The local
field and trace identifications above are written mathematics.

The new result makes both local signs computable by a bounded
number of short lines per orbit even at non-shallow ramified
contacts. It does not imply a nontrivial local class for every
n, nor say anything about tame collisions outside degree
primes. The next obligation is to force one of the resulting
weighted parity or angular sums to be nontrivial in all
remaining prescribed degrees.

```sh
python3 Yamamura/Research/check_arbitrary_ramified_trace.py
python3 scripts/verify.py
```

As a separate beyond-gap cross-check, the actual (not odd-square)
degrees 847 and 10285 from #705 give first-weight layer depths
(31,121) at the identity for p=11 and (30,330) at the root
reducing to 3 for p=11, respectively. The new checker reproduces
both with independent Eisenstein angular evaluation.
