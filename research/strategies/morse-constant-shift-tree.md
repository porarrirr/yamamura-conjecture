# Exact constant-shift squareclass tree at above-degree primes

Refs #1 (scope comment 7568314761), #335/#468/#493.
This is an auxiliary sensitivity calculation for the actual
harmonic coefficients with a variable constant, not a proof
about the single shift t=0 or about all degrees.

For fixed odd p>n and A=L F_n, write its monic reduction
as S²B as in #493. Vary the constant as A_t=A+p t, t in Z_p.
The deflated B and curvature at every stationary point are
fixed. In Q_p squareclasses, away from the finitely many
discriminant-zero t, #493 gives

    Disc(A_t) = [C p^deg(S) product_(xi in S) (t+c_xi)],
    c_xi=A(xi)/p,

where xi is the exact lifted nonidentity n-th root,
the product runs over geometric roots of S, and C is a
fixed unit squareclass. Its residue can be taken as
Disc(B) times (-2)^deg(S) divided by Res(S,A'' mod p).
This is a distribution formula, not an equality of the
unreduced discriminant polynomial.

## All harmonic critical values are distinct

For z^n=1,
F_n(z)=1+integral_0^1 (1-x^n) z/(1-xz) dx.
On the unit circle, the real part of z/(1-xz) is
(y-x)/(1-2xy+x²), y=Re z. For 0<=x<1 its derivative
in y is (1-x²)/(1-2xy+x²)^2>0. Thus distinct real parts
give distinct real parts of the harmonic values. If the
roots have the same real part and are distinct, they are
conjugate; the imaginary part of the integral has the
strict sign of Im z. The values are therefore different.
This is algebraic distinctness in the cyclotomic field,
and remains true after any p-adic embedding. In particular
a critical value is rational over Q_p if and only if
its stationary root is Frobenius-fixed, since Frobenius
acts equivariantly and cannot identify two values.

## Tree and exact Haar measure

At a depth-k rational disk t=b+p^k u track only the orbits
for which b+c_xi is divisible by p^k. For a digit j in F_p,
evaluate a_xi=j+(b+c_xi)/p^k in the corresponding residue
field. If nonzero, the orbit contributes valuation k*d
and unit N(a_xi), where d is the full residue degree of
the stationary orbit; remove it from further recursion.
If zero, keep it in the child at depth k+1. Carry along
the previously finalized valuation and unit, initialized
with deg(S) and C. A node with no retained orbit has a
constant squareclass, so contributes its full mass or 0.

Take K=1+max_(xi!=eta) v_p(c_xi-c_eta) with maximum 0 if
there are fewer than two centers. By depth K each active
rational disk contains at most one geometric center, which
must be Frobenius-fixed. In particular all nonsplit
centers eventually leave the rational tree; they can still
affect earlier unit norms. An optional coefficient bound for
a stopping depth comes from the valuation of the nonzero
discriminant of Res_X(G_n,T-A(X)): every difference of
integral critical values occurs as a squared factor there.
At most deg(S) nodes per depth have active centers.

In an isolated split-center disk, the valuation left to
the one varying linear factor is k+v_p(u-u_0). If the
already finalized valuation is V, the relative mass of
square discriminants in that disk is

    p/(2(p+1))  when V+k is even;
    1/(2(p+1))  when V+k is odd.

Indeed the valuation of a uniform p-adic integer is even
with probability p/(p+1), and the conditional first
nonzero unit is square half the time. The fixed unit C
or the already finalized units only switch the two
equal-sized unit halves. This closes the whole infinite
tail exactly: no truncation probability is needed.
In particular every isolated split-center disk contains
both square and nonsquare perturbations. That fact does
not determine whether the unshifted input is one of them.

## Actual replay

`node Yamamura/Research/check_morse_constant_shift_tree.js`
checks all first-digit integer shifts t=0,...,p-1 on the
four stated rows against independent full integer Bareiss
resultants (184 shifts). The exact square Haar masses on
the entire Z_p disks are:

| n | p | square mass | active behavior |
|---:|---:|---:|:---|
|25|31|449/992|two distinct split tails|
|21|41|20/41|one nonlinear orbit, leaves rational tree immediately|
|27|41|0|no active orbit, constant nonsquare|
|49|71|1|no active orbit, constant square|

The script uses bounded lifting precision for these specific
finite rows; the stopping proof is the distinctness argument
above, not extrapolation from these rows. Lean, Mathlib
Lean 4.36.0 compiles `Yamamura.Research.MorseConstantShiftTree` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.MorseConstantShiftTree` and `Yamamura.Target`; import/axiom audit clean).
gap: evaluate the unshifted leaf of a degree-selecting prime
using constraints beyond variation across the disk.

## Lean verification status

`Yamamura.Research.MorseConstantShiftTree` compiles under Lean 4.36 and is kernel-checked: the finite geometric tail decomposition `∑_{i<n+k} r^i` split at depth `k` — the stationary-center tree branching identity, strict-monotonicity distinctness of critical values, and exact Haar mass arithmetic. Registered as graph node `morse-constant-shift-tree-input`. Unshifted squareclass control at a degree-dependent prime remains unformalized.
