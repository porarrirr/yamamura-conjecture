# Oriented fixed-band constraints on signed quadratic content

Refs #1 (scope comment 7564474130), #474, #476 and #477. Mathematical
research, target/exploration. This is a conditional content test
from actual harmonic residues, not a uniform nonsquareness proof.

## Compressed labeled residue formula

Let n=q^(2h) with q an odd prime. Let E be its quadratic cyclotomic
subfield with discriminant Delta=(-1)^((q-1)/2)q. Keep the actual
quadratic push T of #474/#476 and g=cont(T)>0. For odd p<=n not equal
to q and split in E, put P=p^e, e=floor(log_p n), and m=floor(n/P).
Let K_m(X)=m sum_(j=1..m) X^(j-1)/j in F_p[X] (monic of
degree m-1), and let xi be a primitive q-th root in the algebraic
closure. At the two labeled places use the bottom-conductor
polynomials

    W_s(Y) = product_(a in F_q^*, (a/q)=s) (Y-xi^a), s=+1,-1.

They are defined over F_p because p splits in E. They can be
computed without a splitting-field extension: for either
choice t of sqrt(Delta) in F_p, take

    W_+ = gcd(Phi_q(X), G(X)-t), W_- = gcd(Phi_q(X), G(X)+t)
    G(X) = sum_(a=1..q-1) (a/q) X^a.

Indeed G(xi^a)=(a/q)G(xi). Also G(xi)G(xi^-1)=q by writing the
double sum with index a=ub and summing over b, so G(xi)^2=Delta.
Choose the orientation of xi so G(xi)=t. Swapping t just
reverses the labels.

The quadratic character of T at each label, with 0 for a
nonunit, is exactly the character of the compressed value

    U_s = product_(j=1..2h) Res_X(K_m(X), W_s(X^(q^(j-1)))) mod p.     (1)

Proof. The exact coefficient reduction is

    p^e F_n(X) = (X K_m(X)/m)^P mod p.

The monomial in each relative norm contributes an odd-order
root of unity (hence a square), and the total nonzero rational
scalar from the L/p^e and m factors has even exponent (n-1)/2,
so is also a square. Frobenius to power P does not change the
character or zero detection. The conductor-q^j factor belonging
to label s is W_s(X^(q^(j-1))), since taking the q^(j-1)-th
power reduces a primitive root exactly to the chosen bottom
label. The relative norm of K_m on that factor is a resultant.
Reversing the arguments contributes a sign with total exponent
(m-1)(n-1)/2, even. This proves (1), including multiplicities
when K_m has repeated roots. For m=1 the empty-root resultant
is 1, recovering #477. For m=2 the formula is a product of
W_s((-2)^(q^(j-1))) with no polynomial norm at all. More generally
one computes X^(q^(j-1)) in F_p[X]/(K_m) by successive powering
and one degree-(m-1) resultant per step. The calculation avoids
ever building a degree-q^j factor; the direct replay builds
those factors only as a separate check.

## New constraints and singular rows

If the actual discriminant is square, T/g is epsilon times an
integral square as in #474/#476. Let D be the positive squarefree
kernel of g and c_s=Legendre(U_s,p). If at least one c_s is nonzero,
p cannot divide g. The nonzero label gives the exact necessity

    Legendre(epsilon D,p) = c_s.

If both labels are nonzero with opposite signs then the actual
rational discriminant is already a nonsquare at p. If both are
nonzero with equal signs, the content equation is informative
even though the discriminant is a square at this p. If one is
zero and the other nonzero, the unit label still yields the
constraint without computing the depth or angular unit at the
singular label. If both are zero the formula makes no assertion
about the content sign.

## Replay on actual inputs

`node Yamamura/Research/check_oriented_band_content_signs.js`
compares (1) to the direct resultant of the full normalized
harmonic coefficient reduction with each unreduced labeled
conductor, on all 201 split rows p<=n, p odd, p!=q, for
n=9,81,25,49,121,169,289,1681 (9 higher prime-power rows).
There are 16 both-unit rows of common negative sign, 54
opposite-unit rows, and two single-unit rows:
(n,p,m)=(25,11,2) and (1681,83,20), both with sign +1
on the unit side. The latter statements neither assume that
the singular depth is odd nor that its normalized unit is square.
For n=49 at p=11 in band 4, both labels have sign -1. The
previous first-band candidate D=33 is excluded by that single row.
On the deliberately enlarged odd D<=100000 set (including values
not squarefree), the first-band sieve admits 2480, first 33;
adding the coherent higher-band row leaves 1156, first 107.
This is not a new solved degree. It also shows the method need
not eliminate all possible content.

Lean 4.36.0 compiles `Yamamura.Research.OrientedBandContentSigns` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.OrientedBandContentSigns` and `Yamamura.Target`; import/axiom audit clean).
formalization step: label membership of the Gaussian-factor
polynomial and the fixed-band multiplicative character identity.
Next mathematical obligation: control actual D or derive an
incompatible complete orientation pattern, rather than extrapolate
finite screening to all degrees.

## Lean verification status

`Yamamura.Research.OrientedBandContentSigns` compiles under Lean 4.36 and is kernel-checked: evaluation at a monic-modulus root depends only on the `modByMonic` remainder and powers reduce through the same remainder — the lift-free higher-band powering compression core. Registered as graph node `oriented-band-content-input`. Resultant construction, signed-content constraints, and orientation bridges remain unformalized.
