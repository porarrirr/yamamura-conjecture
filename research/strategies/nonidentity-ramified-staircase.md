# Exact wild-layer staircase above a nonidentity tame orbit

Refs #1 (target/exploration), #40/#80, #100/#105, #110,
#113/#116 (depth-independent even-orbit parity).
Primary role: mathematical research; the first weighted geometric block cancellation is Lean verified, while arbitrary-layer coefficients are not. Target, graph and route unchanged.

Let p be odd, m prime to p, a>=1, h=floor(log_p m), n=m p^a,
and A=p^(h+a)F_n. Fix a nonidentity tame m-th root omega. In
the normalized p-adic valuation v(p)=1, suppose
L_1(bar omega)=sum_(r=1)^(p−1) bar omega^r/r is nonzero.
For a wild root xi of exact order p^j with 1<=j<=a, put
k=a−j+1. Then
\[
 v(A(\omega\xi)-A(\omega))=h+2k+\frac1{p-1}.
\]
In particular, if s=v(A(omega)) is finite, it is integral
(the tame extension is unramified) and
\[
 v(A(\omega\xi))=\min(s,h+2k+1/(p-1)).
\]
There is no assumption on how deep s is. The identity tame root
and roots where the finite logarithm vanishes are excluded.

### Derivation

Put t=omega^(p^a), u_i=z^(p^(a-i)) for z=omega xi.
Partitioning indices according to their p-valuation gives the exact
expansion
\[
 A(z)=p^{h+a}+p^h H_m(t)+\sum_{i=1}^a p^{h+2i}T_{i,t}(u_i),
\quad
 T_{i,t}(U)=\sum_{1\le r<p^i,\,p\nmid r}U^r
                 \sum_{b=0}^{m-1}\frac{t^b}{p^i(bp^i+r)}.
\]
The inner sum is integral in the tame ring, since the numerator
before dividing by p^i vanishes modulo p^i by the geometric sum.
Expanding reciprocal denominators one digit further gives
\[
 \bar T_{i,t}(U)=\frac{\bar m}{1-\bar t}\,
 G_{p^{i-1}}(U^p)\, L_2(U),\qquad
 L_2(U)=\sum_{r=1}^{p-1}U^r/r^2 .
\]
To see this, sum the first reciprocal correction
−b/r² over b, using sum b t^b=−m/(1−t), and group r by its
nonzero residue modulo p. The geometric factor comes from the
p^(i−1) representatives of each residue. Its derivative is zero
in characteristic p. At u_(i,0)=omega^(p^(a-i)), the geometric
factor is nonzero: both its numerator and denominator are
differences of 1 and nonidentity tame roots. Also
U L_2'(U)=L_1(U). Since the reduced u_(i,0) is a Frobenius
conjugate of bar omega, the derivative of T_(i,t) is a unit there.

For i<k, u_i=u_(i,0) since xi has order p^j. At i=k, the
relative change u_k/u_(k,0) is a primitive p-th root, so
its difference from 1 has valuation 1/(p−1). The integral
Taylor expansion, with unit derivative, has a strictly dominant
linear term. For i>k the prefactors themselves already have
valuation at least h+2k+2, and the T polynomials are integral.
This proves the exact staircase and the min formula.

### Frobenius orbit contribution (including odd nonlinear orbits)

Let f be the size of the tame Frobenius orbit and K/Q_p its
unramified field. The orbit contribution to the valuation of
Res(G_n,A) is exactly
\[
 f\Bigl[s+\sum_{j=1}^a (p-1)p^{j-1}
                  \min(s,h+2(a-j+1)+1/(p-1))\Bigr].
\]
Modulo 2, this simplifies to
\[
 f\bigl(s+\#\{1\le k\le a:h+2k<s\}\bigr).
\]
The normalized unit of each wild level j>=1, after the full
tame orbit product, is **1** modulo p. On the integer branch the
leading residue before the orbit product is the tame leading
unit to the power phi(p^j), a multiple of p−1. On the fractional
branch it is a tame unit to that same power, times the leading
unit of the norm of (xi^(p^(j−1))−1), which is 1 after removing
p^(p^(j−1)) because each primitive p-th root occurs p^(j−1)
times and their shifted product is p. Taking the remaining
unramified norm to F_p makes the tame unit's (p−1) power 1.
Thus the full orbit's normalized unit equals just that of the
tame factor: Norm_(K/Q_p)(A(omega)/p^s) mod p. Unlike the
even-orbit parity result, this determines odd-degree contributions
as well, whenever the finite logarithm does not vanish.

### Reproduction and limits

- node Yamamura/Research/nonidentity_ramified_staircase.js
  Exact BigInt difference norms for five cyclotomic layers, plus
  eight synthetic tame-digit controls immediately below and above
  each fractional threshold. The samples include j<a with k=2 and
  k=3. The expected cancellation control (m,p,a,d,j)=(3,11,2,3,1)
  gives valuation 84 versus the uncorrected lower bound 82. The
  synthetic controls exercise the formulas but are not actual
  additional deep roots of F_n.
- node Yamamura/Research/deep_ramified_cubic_seeds.js
  Enumerate irreducible cubics of every leading-band H_b for
  p in {3,5,7,11,13,17,19}; retain odd tame orders. The five
  candidates are at p=11 (order 665,b=7), p=13 (order 549,b=4,10),
  p=19 (orders 1143,3429,b=12,14). In the unramified cubic rings,
  for all odd m<=500000 with p not dividing m and v(B(1))<=h+1,
  none gave v(B(omega))>=h+2. This is only a cubic seed search,
  not an exclusion of cubic singularities at lower valuations,
  nor of arbitrarily large m or other residue degrees.

Both sets were exercised in hosted V8 using exact integer arithmetic.
Standalone Node, Lean, cache, standard tests and verifier not run.
First formal goal: the integral block identity and mod-p derivative
for arbitrary i. Next: lake exe cache get; python3 -m unittest
discover -s tests; python3 scripts/verify.py. Remaining obstacle:
uniform existence of a discriminant witness (especially square
degrees), finite-log zero cases, and the separate identity fiber.
