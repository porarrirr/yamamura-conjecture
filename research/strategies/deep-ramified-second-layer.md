# Deep nonidentity ramified fibers: second harmonic layer

Refs #1 (target/exploration), #40, #45, #80. Primary role: mathematical
research. Partially formalized: the weighted geometric-block identity underlying `sum_b b*t^b=-m/(1-t)` is kernel-checked; the valuation/Taylor argument is not. New delta:
an integral second-layer expansion and a derivative-controlled fractional
valuation when that layer cancels. It certifies two explicit infinite
degree families beyond the depth hypothesis of #40.

## General expansion

Let p be an odd prime, m odd, p not dividing m, h=floor(log_p m),
a>=2, q=p^a, n=mq, A=p^(h+a) F_n, B=p^h H_m with
H_m(X)=sum_{j=1}^m X^j/j. Work in a finite p-adic splitting field with
v(p)=1. Every n-th root is uniquely z=omega eta with omega^m=1,
eta^q=1. For omega != 1 put t=omega^q, u0=omega^(p^(a-1)),
u=z^(p^(a-1)), so u^p=t. The omega and t lie in an unramified
extension. Define the integral polynomial over that extension

    T_t(U) = sum_{r=1}^{p-1} U^r * (1/p) *
                         sum_{b=0}^{m-1} t^b/(bp+r).

Indeed the inner sum is zero modulo p, since t!=1, t^m=1.
Expanding each denominator to second order gives

    T_t(U) mod p = m/(1-t) * sum_{r=1}^{p-1} U^r/r^2.

Here sum_b b*t^b=-m/(1-t), by differentiating the geometric sum.
No residue characteristic division by zero occurs: reduction of the
prime-to-p roots is injective.

Exact layer decomposition, with all valuations normalized:

    A(z) = B(t) + p^(h+a) + p^(h+2) T_t(u) + E,
    v(E) >= h+4.

Proof: split terms according to v_p(index)=a-k, k=0,...,a,
with the remaining indices of valuation <a-k (when k=a)
included as follows: indices with valuation >=a give B(t) exactly,
indices with valuation a-k for 1<=k<=a give
p^(h+k) sum_{1<=j<=mp^k,p not dividing j} z^(p^(a-k)j)/j.
For each such k write j=b p^k+r, 0<=b<m,
1<=r<p^k, p not dividing r. The power factors as t^b times
z^(p^(a-k)r); the inner b-sum is divisible by p^k because
1/(bp^k+r) is congruent to 1/r modulo p^k and sum_b t^b=0.
Thus k>=2 contributes valuation at least h+2k>=h+4.
The k=1 contribution is exactly p^(h+2) T_t(u).

Two consequences for each fixed nonidentity omega:

* If v(B(t))>=h+2 and
  B(t)/p^(h+2)+T_t(u0)+[a=2] is a unit,
  every eta in the fiber has v(A)=h+2. This follows because u
  reduces to u0, and the displayed remainder has larger valuation.
* For a>=3 define C=B(t)+p^(h+a)+p^(h+2)T_t(u0).
  If v(C)=h+3 and T_t'(u0) is a unit, then
  v(A)=h+3 for eta of order dividing p^(a-1); for eta of exact order
  p^a, v(A)=h+2+1/(p-1).
  In the latter case u-u0=u0*(eta^(p^(a-1))-1) has valuation
  1/(p-1); the integral Taylor remainder has strictly larger
  valuation than the linear term. Since p>=3, this term also has
  strictly smaller valuation than C and E.
  The fiber's total valuation is exactly
  p^(a-1)*(h+3)+p^(a-1)*(p-1)*(h+2)+p^(a-1),
  congruent to h modulo 2.

For other nonidentity roots with v(B(t))=0, A is a unit.
For omega=1, if v(B(1))<=h+1 and a>=2, the argument of #40
applies to that fiber alone: the k=1 sum vanishes in the residue
field by sum_{r=1}^{p-1}1/r=0; the constant and remaining layers
have strictly larger valuation than B(1). Hence every eta has
valuation v(B(1)), and the contribution of eta!=1 is
(q-1)*v(B(1)), even.

## Explicit certificates at p=11

For (m,h)=(85,1),(475,2), the reduction of B is
H_floor(m/p^h)(X)^(p^h) over F_p. The gcd of G_m and the small
H polynomial is X-3 in both cases. G_m is separable, so the only
singular nonidentity root is the Teichmuller lift of 3, of order 5.
It is fixed by Frobenius, so t=u0 is that lift for every a.
The supplied exact modular checker obtains:

    m    h  B(t)/p^(h+2) mod p   v(B(1))<=h+1
    85   1             4             yes
    475  2             6             yes

Let C0=B(t)+p^(h+2)T_t(t), computed as
B(t)+p^(h+1) sum_{1<=j<=mp,p not dividing j} t^j/j.

For m=85: C0/p^3=2 mod 11. For a=2 the extra constant changes
this to 3, still nonzero; for a>2 it does not change it.
The singular fiber contributes 3*11^a. All other nonidentity
fibers are units; the identity fiber contributes an even integer.
For even a>=2 the degree is 1 mod 4, and

    v_11(disc F_n) = a-(a+1)(n-1)+3*11^a
                     +(11^a-1)*v_11(B(1))

is odd. Thus n=85*11^(2k), k>=1, is certified.

For m=475: C0 is divisible by 11^5 and C0/11^5=2 mod 11.
The logarithmic derivative t*T_t'(t)=1 mod 11, hence a unit.
For a=3 the constant changes the normalized C0 to 3; for a>3
it does not change it. The second consequence applies: each of
11^(a-1) low-order roots has valuation 5, and each of
10*11^(a-1) remaining roots has valuation 4+1/10.
The singular fiber's total valuation is 46*11^(a-1), even.
The identity contribution is even and all others are units.
For odd a>=3, n=1 mod 4 and

    v_11(disc F_n) = a-(a+2)(n-1)+46*11^(a-1)
                     +(11^a-1)*v_11(B(1))

is odd. Thus n=475*11^(2k+1), k>=1, is certified.

Both valuation identities use F_n'=G_n and
disc(F_n)=(-1)^(n(n-1)/2) n p^(-(a+h)(n-1)) Res(G_n,A).
The known alternating-group containment and irreducibility in the
literature then imply the corresponding Galois-group instances.
No claim of a formalized literature bridge.

## Verification / limits

Python 3.13.5 standalone checker passed both finite certificates;
no full-degree resultant was computed. Exploratory search of split
odd-order roots p<150 and odd m<min(4000,p^4) with p not dividing m,
using cumulative H_m and Teichmuller evaluation, found these two
deep singular seeds. The proof does not depend on exhaustiveness.
For m=475 the second layer really cancels; using only the first
consequence would fail. Further cancellation (nonunit derivative,
or v(C)>h+3) is not covered by the second consequence; the latter
condition could be relaxed for the primitive portion alone.

Lean/cache/repository tests/verifier NOT RUN: Lean/lake unavailable.
First formal obligation: geometric-block cancellation in the
coefficient valuation ring, followed by the integral Taylor
valuation and cyclotomic valuation. Replay:
    python3 Yamamura/Research/check_deep_ramified_second_layer.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No change to Target.lean, graph, active route, or final theorem.
