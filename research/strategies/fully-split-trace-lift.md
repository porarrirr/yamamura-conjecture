# A filtered binomial trace for actual fully split critical values

Refs #1, #11, #24, #623, #650, #653, #663–#665.
This is an actual evaluation criterion and a limitation on
angular extrapolation, not a universal prime selector.

## Small trace and its second p-adic digit

For p≥5 prime and 2≤k<p, put n=floor((p−1)/k).
Let T_(m,k)(X) be the trace of Z^m in the rank-k algebra
with monic polynomial (Z−1)^k−(−1)^k X. Over a splitting
extension write z=1−η y, η^k=1 and y^k=X. The root-of-unity
filter gives the exact integer identity

    T_(m,k)(X) = k Σ_{j=0}^{floor(m/k)}
                        (−1)^(k j) binom(m,k j) X^j.       (1)

In particular the trace of every Z^i with 0≤i<k is k.
For any evaluation ring it therefore suffices to compute
the remainder of Z^m modulo the degree-k monic polynomial
and multiply the sum of its coefficients by k. One residue
evaluation costs O(k² log m) ring operations by binary
powering and ordinary monic reduction, no roots required.

Set A_p(Z)=Σ_(i=1)^(p−1) Z^i/i over Z_p,
L_p=A_p mod p, B_p(Z)=Σ_(i=1)^(p−1) H_(i−1) Z^i/i mod p,
and C_p(Z)=Σ_(i=1)^(p−1) Z^i/i² mod p. For 1≤i<p,

    (−1)^(i−1) binom(p,i)/p
       = (1/i) Π_(j=1)^(i−1) (1−p/j)
       ≡ (1−p H_(i−1))/i                 (mod p²).

The roots of unity select the terms of A_p and B_p at
multiples of k, and k≠0 mod p. Thus for any integral
evaluation X the actual value is

    F_n(X) ≡ 1+(k−T_(p,k)(X))/p
                  + p Σ_(j=1)^n H_(kj−1) X^j/j    (mod p²).     (2)

Compute T modulo p³ before dividing by p. Formula (2) is
an exact first-digit singularity test at p even without
the correction, but the correction is necessary to decide
the next digit. The correction is over F_p only. When
p=kn+1 and X is an n-th root, this applies to the actual
fully split lower/upper probes without constructing
any shifted-coset roots or choosing a lift branch.

The correction is also the **negative filtered finite
dilogarithm**: B_p(Z)=−C_p(1−Z). For orientation, see
[Besser, Finite and p-adic Polylogarithms](https://arxiv.org/abs/math/0006051)
and [Elbaz-Vincent and Gangl, On Poly(ana)logs I](https://arxiv.org/abs/math/0008089).
Here is a direct proof of the identities used. The finite log
is the mod-p reduction of (1−Z^p−(1−Z)^p)/p, so
L_p(1−Z)=L_p(Z). As (1−Z)B_p'(Z)=L_p(Z), differentiation
of −C_p(1−Z) gives the same polynomial; both have degree
<p and constant 0, using Σ i^−2=0 in F_p. Also,

    L_p(Z)^2/2 = −Z^p C_p(Z) − (1−Z^p) C_p(1−Z).            (3)

Differentiate and use L_p'=(1−Z^(p−1))/(1−Z).
The residual has derivative zero and degree <2p,
hence is a+b Z^p; its values at 0 and 1 kill both.
Thus the correction in (2) is −p times the sum of
C_p(1−z) over z^k=X, with no ambiguity from the k-th
root y or the choice of η. The checker evaluates this
correction both directly and by that independent coset
sum at the order-67² anchor below.

## Why pointwise Möbius symmetries do not remove the correction

On F_p excluding 0 and 1, the inversion equation is
C_p(1/z)=C_p(z)/z, and (3) gives a reflection equation
with prescribed L_p. The rational function

    U(z) = (2z−1)(z+1)(z−2)/z

satisfies the two homogeneous equations
U(1/z)=U(z)/z and U(1−z)=−z U(z)/(1−z), by direct algebra.
Hence even the two equations on the entire Möbius orbit
do not determine the corrected digit. This ambiguity
survives the trace: for k≥3 and a split coset z^k=x≠1,

    Σ U(1−z) = k [2/(1−x)−4],

since U(1−z)=−4−z+2z²+2/(1−z) and the reciprocal sum is
k/(1−x). The ambiguity vanishes at x=1/2, but not
generically. This is a limitation of **pointwise**
functional equations without polynomial/differential
constraints; it is not a competing actual finite dilogarithm.
The differential relation and the degree bound do
determine the actual B_p exactly.

## A dissection keeping the same number of summands

Suppose p=kn+1 and 1≤u<p. Replace (m,k) in (1) by
(up,uk). The trace still has degree n. For j≤n set
h=floor(ukj/p), r=ukj−hp; then 1≤r<p, h<u. Expanding

    binom(up,hp+r) = binom(up,hp)
                     ((u−h)p)_(falling r) / Π_(i=1)^r(hp+i)

and using the elementary coefficient identity
(1+Z)^(up)≡(1+Z^p)^u mod p for binom(up,hp) gives

    (uk−T_(up,uk)(X))/p
       ≡ Σ_(j=1)^n (−1)^h binom(u,h)(u−h) X^j/j (mod p).

The critical point is that k and the exponent are scaled
together. At u=2 the weights ±2 change sign exactly
at n/2, so one trace of order 2k and the original
order-k trace recover the two half sums, without a
breakpoint root condition. No claim is made that the
dissection itself forces a private root or odd depth.

## Exact arithmetic and failure of the naive lift

At the actual strict-Q3 degree n=643², p=9,922,777=24n+1,
the complete nonidentity gcd is the single root 8,340,349
of exact order n. Its Teichmüller lift 75,032,862,802,932
gives true divided digit 4,264,239, verified independently
by the dense original harmonic evaluation. Thus this is
an actual private upper odd valuation in the fully split
sector. This degree was already covered by other means;
the certificate identifies a specific above-degree prime.

At the actual, non-Q3 control n=67², p=17,957, the
uncorrected divided digit of the unique upper root is
12,815 (nonsquare), whereas the correction 12,100 gives
6,958 (square). This changes the local angular unit,
not the odd valuation. At the expressly shifted Q3
control of #663 (n=79² and constant 568057 at p=37,447),
the two corrected depths are one and the full local
unit is square. Dropping the correction makes it
nonsquare despite still finding both singular roots.
See the separate failure record.

## Replay and scope

    python3 Yamamura/Research/check_fully_split_trace_lift.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean checks the constant-basis trace and dissection
midpoint, precision/quotient algebra, derivative
rigidity below characteristic, homogeneous Möbius
ambiguity and numerical arithmetic. The binomial
filter, finite-log and finite-dilog identities and
local/discriminant connections are written proofs
and independently replayed arithmetic. They are
not linked to a complete theorem for Yamamura's conjecture.

First outstanding goal: ensure an actual private upper
root, nonsquare angular class, or other odd witness at
each prescribed degree. Formula (2) tests a given probe
and does not overrule the selector obstructions of #665.
