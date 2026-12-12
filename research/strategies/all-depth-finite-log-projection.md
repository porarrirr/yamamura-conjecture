# All-depth primitive harmonic projections and exact long-tail values

Refs #1, #495, #677, #679, #680. Mathematical research. No fixed target,
result, route, graph or toolchain changes.

## The first higher-digit obstruction in the actual polynomial

The two-digit, dilogarithm-free projection in #679 **does not stay
logarithm-only at the third digit**. The explicit correction in the
weighted inversion sum of the complete finite log is
\[
 -2p^2\,L_3(x)/(1-x^p)\pmod {p^3},\qquad
 L_j(x)=\sum_{i=1}^{p-1}x^i/i^j .
\]
For the actual strict-Q3 degree \(n=25\), \(p=31\), the two stationary
roots \(2,4\bmod31\) have nonzero reconstructed third-digit corrections
8 and 3 respectively. This is independent of changing the constant.
At the actual test \(n=3,p=11\) it supplies the missing \(2p^2\) in
#677's projection example. This only refutes dropping the term in
the stated projection, not a different formula for the same value.

## Exact formula at arbitrary prescribed precision

Let \(p\) be odd, \(x\) be a unit in an unramified extension with
\(1-x\) a unit, and \(S=x^p\). Define
\[
 R(x)=\frac{(1-x)^p}{1-x^p},\quad
 \Lambda(x)=-\frac1p\log R(x),\quad
 A_j(S)=(S\partial_S)^j(1-S)^{-1},\quad
 B_j(S)=\frac{1-S}{S}A_j(S).
\]
The logarithm here is on \(1+p\mathcal O\). For \(k\ge1\) there is the
primitive harmonic identity
\[
 \Lambda(x)\equiv \sum_{j=0}^{k-1}(-p)^j A_j(S)L_{j+1}(x)\pmod {p^k}.
\]
For proof in the formal variable \(X\), the logarithm has primitive
harmonic coefficients:
\(-p^{-1}\log R(X)=\sum_{i\ge1,p\nmid i}X^i/i\), by ordinary formal
logarithms. Split \(i=ap+b\) with \(1\le b<p\), then use
\((ap+b)^{-1}\equiv\sum_{j<k}(-p)^j a^j/b^{j+1}\pmod{p^k}\).
The geometric moments are \(A_j\). The result holds as an identity in
\((\mathbb Z/p^k)[X,(1-X^p)^{-1}]\): the p-adic log can be truncated
there since the coefficient of its \(r\)-th term has valuation
\(r-1-v_p(r)\), and the localization embeds in the formal series
ring. It can therefore be evaluated at the stated units.
Independently, coefficient periodicity gives
\[
 (1-x^{p^k})\Lambda(x)\equiv
  \sum_{1\le i<p^k,\ p\nmid i}x^i/i\pmod {p^k}.
\]

Write \(\Pi(x)=S^{-1}L_1(x)+S L_1(x^{-1})\).
Since \(R(x^{-1})=R(x)\), eliminating the top finite logarithm gives
\[
 \Pi(x)\equiv(S+S^{-1}-2)\Lambda(x)+
 \sum_{m=2}^{k-1}p^m
 \left[-1+(-1)^{m+1}\frac{(1-S)^2}{S}A_m(S)\right]L_{m+1}(x)
 \pmod {p^k}.
\]
To see the proper-binomial cancellation, use
\[
 L_{r+1}(x^{-1})\equiv
 (-1)^{r+1}S^{-1}\sum_{j\ge0}
   \binom{r+j}{j}p^j L_{r+j+1}(x)
\]
with the sum cut to the needed precision. For \(r\ge1\),
\(B_r(S^{-1})=(-1)^r S B_r(S)\) by differentiating the inverted
geometric series. Thus the two appearances of \(B_m\) cancel at
weight \(m\), leaving \(\sum_{r=1}^{m-1}(-1)^r\binom mr B_r\).
The generating identity
\(\sum_{r=0}^m(-1)^r\binom mr A_r=1+(-1)^m S A_m\) for \(m>0\)
comes from the powers \((1-a)^m\) in the geometric series. It yields
the displayed closed coefficient. The sum is empty through \(p^2\);
at \(p^2,p^3\) its first coefficients are respectively
\(-2/(1-S)\) and \(6S/(1-S)^2\).
No special assumption on the residue degree or action of Frobenius
on \(x\) was used.

## Reconstruction and control of genuine paired depths

For odd \(3\le n<p\) and nonidentity \(n\)-torsion \(x\), put
\(g=p-n\), \(h=(p-1)/2\), and \(H_{j,r}(X)=\sum_{1\le u\le j}X^u/u^r\).
Use \([U](x)=U(x)+U(x^{-1})\), as a pair sum even when inversion is
not Galois. Tail reflection gives the exact first projection through
any prescribed \(p^k\):
\[
 B=[X^{-p}F_n](x)\equiv S+S^{-1}+\Pi(x)
                  +\sum_{m=0}^{k-1}p^m[H_{g-1,m+1}](x).
\]
For the second, let \(z^2=x\) be the odd-order square root and \(w=z^{-p}\).
The identity \(L_1(z)+L_1(-z)=H_{h,1}(x)\) gives, with
\(E=H_{n,1}-H_{h,1}\),
\[
 A=wF_n(x)+w^{-1}F_n(x^{-1})
 \equiv w+w^{-1}+\Pi(z)-\Pi(-z)+wE(x)+w^{-1}E(x^{-1}) .
\]
Solving the same two-by-two system as in #679 recovers both actual
values mod \(p^k\). Since \(w^2-1\) is a unit, the minimum of the two
critical depths is exactly \(\min(v_p(A),v_p(B))\); if the two depths
differ the individual leading digits are recoverable at sufficient
precision. This is an exact evaluation at any requested depth, **not a uniform upper
bound on the requested depth** and not selection of a witness prime.

For controlled deep tests, the **actual** \(n=25,p=31\) first digits
at \(x=2,4\) are 10 and 6. Adding an integer constant \(c\equiv0\bmod p\)
can therefore set the first packet to any depth \(j\ge2\), with
prescribed unit, without changing the second packet's depth 1.
All other residues remain nonsingular. The full shifted discriminant
has valuation \(j+1\); choosing the unit controls the angular sign
when \(j+1\) is even. Exact resultant replays at shifts 7378,
810774, and 21098445 give depths 3, 4 and 5 for the full
discriminant. These replays are explicitly deformations, not new
unshifted exceptions or new degrees.

## Arbitrary leading band and precision in a tame field

There is also a direct long-tail form through any prescribed \(p^k\)
for the actual \(p^aF_N(x)\) at \(a=\lfloor\log_p N\rfloor\) and
a tame unit \(x\) with nonidentity residue. It does not assume a
terminal band or \(N<p\). For each \(m=0,\ldots,\min(a,k-1)\), set
\[
 i=a-m,\quad \lfloor N/p^i\rfloor=bp+r,\quad z=x^{p^i},\quad S=z^p .
\]
Split contributions by \(v_p(j)=i\); those with \(a-i\ge k\) vanish.
For each weight \(0\le \ell<k-m\) the contribution is
\[
 p^m(-p)^\ell\bigl(G_\ell(b,S)L_{\ell+1}(z)
               +b^\ell S^b H_{r,\ell+1}(z)\bigr),
 \quad G_\ell(b,S)=A_\ell(S)-S^b\sum_{t=0}^{\ell}
                   \binom\ell t b^{\ell-t}A_t(S).
\]
Add the original constant \(p^a\). This comes from the complete
blocks and the remaining partial block in \(j=p^i(ap+b')\); the
finite geometric moment \(G_\ell=\sum_{0\le d<b}d^\ell S^d\) is
the difference between the two infinite moments as rational
functions. Only \(p-1\) finite harmonic terms per weight are needed,
regardless of the high digits of \(N\). This is a **tame evaluation**;
separate wild branches of the discriminant are not claimed here.
An independent replay recovers the actual normalized depth-two
digits at both the large \(p=59\) and \(p=3511\) anchors of #680.

## Verification and next obligation

    python3 Yamamura/Research/check_all_depth_finite_log_projection.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The checker compares raw finite harmonic sums to both projections and
the reconstructed values, tests the independent period identity,
replays exact shifted integer resultants, and compares the arbitrary
band formula to literal coefficients and #680's two large controls.
Lean checks reciprocal remainders, top-binomial cancellation,
the first two correction coefficients and the reconstruction numerator.
The formal power-series, polylogarithm and local-field links are
written mathematics.

Next: prove that these actual depth and unit data force a surviving
witness at a prime selected for each prescribed strict-Q3 prime square.
The ability to evaluate a deeper cancellation is not proof that a
noncancelling prime exists.

For a fixed \(p>n\), the reconstruction is guaranteed to finish by
increasing precision. The actual \(F_n\) does not vanish on the unit
circle: in \((1-X)F_n=1-\sum_{j=2}^n X^j/(j(j-1))-X^{n+1}/n\), equality
at a unit root would force both \(X^2=X^3=1\) and hence \(X=1\),
but \(F_n(1)>0\). More quantitatively, if \(x\) has order \(d\mid n\)
and residual degree \(f\), its depth is at most
\(\phi(d)\log_p(L(1+H_n))/f\), where \(L=\operatorname{lcm}(1,\ldots,n)\).
Apply the absolute bound on the nonzero integer norm of \(L F_n(x)\)
and the contribution \(f\) times the chosen depth; \(L\) is a \(p\)-unit.
This bound is only a per-prime termination argument.
