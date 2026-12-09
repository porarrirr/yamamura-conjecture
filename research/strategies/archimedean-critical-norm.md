# An exact real integral for the critical norm

Refs #1 (exploration, target), #3/#24 (cyclotomic reductions), #53/#62
(primitive norm prime support and cancellation).
Primary role: mathematical research; finite root-filter algebra is Lean verified, while interpolation/integral/asymptotic arguments are not. Target, proof graph, and active route unchanged.

## Claims

Write $H_n=\sum_{k=1}^n 1/k$, $L=\log n$, and
$P_{n,d}=\prod_{\zeta^d=1}F_n(\zeta)$ for $d\mid n$. Then:

1. For fixed $n$, $P_{n,d}>1$ and strictly decreases as $d$ runs over
   the odd divisors of $n$ in increasing order. In particular, for
   every odd prime power $n=q^a$,
   $0<\operatorname{Res}(\Phi_n,F_n)=P_{n,n}/P_{n,n/q}<1$.
2. For fixed positive integer $h=n/d$ and $n\to\infty$ through
   multiples of $h$, $\log P_{n,d}=H_h/L+O_h(L^{-2})$.
   For fixed odd prime $q$, the log of the primitive resultant at
   $n=q^a$ is $(1-H_q)/L+O_q(L^{-2})$ as $a\to\infty$.
3. For all $n\to\infty$, the positive critical norm satisfies
   \[
   R_n=\operatorname{Res}(1+\cdots+X^{n-1}, F_n)
       =\frac{1}{H_n}-\frac{1}{2(\log n)^3}+O((\log n)^{-4}).
   \]
   Consequently the magnitude of the discriminant is $nR_n$, with
   the same signed correction scaled by $n$.

None of these claims by itself proves a rational number nonsquare.
In particular, the primitive inequality is not an isolation or
odd-valuation statement.

## Proof candidate: holomorphic interpolation and root filter

The finite sum facts that a nontrivial `n`th root has zero geometric sum and that the sum at `1` is `n` are kernel-checked in `Yamamura.Research.ArchimedeanRootFilter`.

Use
\[
B_n(z)=1+\int_0^1(1-t^n)\frac{z}{1-tz}\,dt
=1+\sum_{k\ge1}\left(\frac1k-\frac1{k+n}\right)z^k .
\]
The absolutely summable power series telescopes at any $n$th root of
unity, including $1$, giving $B_n(\zeta)=F_n(\zeta)$. In the upper
half-plane it has positive imaginary part because
$\Im(z/(1-tz))=\Im z/|1-tz|^2$. It is strictly increasing on
$(-\infty,1)$ by differentiation under the integral. At $-r<0$ it is
strictly above $1-\log(1+r)$, and tends to $-\infty$ as $r\to\infty$
(e.g. by monotone convergence in its integral). It has a unique real
zero $-r_n$, with $r_n>e-1$. Thus its upper-half-plane logarithm
has imaginary part between $0$ and $\pi$.

Let $\phi_n(x)=\arg B_n(x+i0)$ for $x>1$. The boundary imaginary
part of the logarithm is $\pi$ for $x<-r_n$, $0$ for
$-r_n<x<1$ and $\phi_n(x)$ for $x>1$. The Poisson formula for a
bounded harmonic function on the half-plane now gives
\[
\log B_n(z)=\log(1+z/r_n)
 +\frac{1}{\pi}\int_1^\infty\phi_n(x)\frac{z}{x(x-z)}\,dx.
\]
Indeed the imaginary parts are the same Poisson integral, since the
imaginary part of the subtracted Cauchy kernel is
$\Im z/|x-z|^2$; the real constant is fixed by $B_n(0)=1$. The
identity extends by reflection into the disk and to its boundary by
radial limit. To justify the radial limit at $1$, use
$\phi_n(x)=O_n(x-1)$ near $1$ from the boundary formula below; this
also gives an integrable majorant for the kernel there.
At other unit-circle points the positive cut is at positive distance.

Summing over $d$th roots gives
\[
\log P_{n,d}
 = \log(1-(-1/r_n)^d)
 + \frac1\pi\int_1^\infty
          \phi_n(x)\frac{d}{x(x^d-1)}\,dx. \tag{1}
\]
For the negative factor use the product of $1+\zeta/r_n$; for
the integral use $\sum_{\zeta^d=1}\zeta/(x-\zeta)=d/(x^d-1)$.
The sum of logarithms is real by conjugation, since the real
unit-circle values ($1$ and possibly $-1$) are positive. For odd $d$
both terms are strictly positive, and each term is strictly
decreasing in $d$ (for fixed $x>1$, $d/(x^d-1)$ decreases).
This proves the first claim.

## Expansion of the integral

The series gives
\[
B_n(z)=1-(1-z^{-n})\log(1-z)+z^{-n}\sum_{k=1}^n z^k/k .
\]
At $x=e^{u/n}$ on the upper rim, its imaginary part is
$\pi s(u)$ for $s(u)=1-e^{-u}$. Its real part is
\[
T_n(u)=1-s(u)\log(e^{u/n}-1)+e^{-u}\sum_{k=1}^n e^{uk/n}/k .
\]
This tends to $1+H_n$ at $u=0$, proving the endpoint claim used above.
Writing $\gamma$ for Euler's constant, set
\[
A(u)=1-s(u)\log u
 +e^{-u}\left(\gamma+\int_0^1\frac{e^{ut}-1}{t}\,dt\right).
\]
Uniformly for $0<u\le L$, we have
$T_n(u)=L+A(u)+O((1+u)/n)$. The log correction
$\log[(e^{u/n}-1)/(u/n)]$ is between $0$ and $u/n$.
The harmonic sum is $L+\gamma+O(1/n)$, and the remaining sum is the
right Riemann sum of the increasing function
$(e^{ut}-1)/t$: its error after multiplication by $e^{-u}$ is at
most $1/n$. Also $T_n(u)\ge L-\log(\max(1,u))-O(1)\ge L/2$ there
for large $n$: apply the formula for $T_n$ and keep only $H_n$ in its
sum. We can use $|A(u)|=O(1+u+|\log u|s(u))$.

Equation (1) now has integral
$\int_0^\infty\phi_n(e^{u/n})/[\pi h(e^{u/h}-1)]\,du$.
The tail $u>L$ contributes $O_h(e^{-L/h})$ since $\phi_n\le\pi$.
On the rest, expand
$\phi_n=\arctan(\pi s/T_n)$ using $T_n\ge L/2$.
The reciprocal expansion has integrated error $O_h(L^{-3})$:
pointwise its error after division by $\pi$ is at most a constant
times $s(u)[(1+A(u)^2)/L^3+(1+u)/(nL^2)]$.
Both weighted errors are integrable since $s(u)=O(u)$ at zero and
the weight decays exponentially. The negative-root term is
$O((e-1)^{-d})$. Finally
\[
\int_0^\infty\frac{1-e^{-u}}{h(e^{u/h}-1)}\,du
 =\int_0^\infty\sum_{j=1}^{h}e^{-jv}\,dv=H_h.
\]
For $h=1$ the second integral coefficient is
$\int_0^\infty e^{-u}A(u)\,du=1+\gamma$. Here
$\int (e^{-u}-e^{-2u})\log u\,du=-\gamma/2+(\log2)/2$,
and the inner integral term contributes $(\log2)/2$ by Tonelli and
$\int_0^1 (1/(2-t)-1/2)\,dt/t$. Thus
$\log P_{n,n}=1/L-(1+\gamma)/L^2+O(L^{-3})$.
Subtracting $\log(1+H_n)$ gives
$\log(H_n R_n)=-1/(2L^2)+O(L^{-3})$, proving the signed expansion.

## Checks and limitations

Run: node Yamamura/Research/archimedean_critical_norm.js.

Executed the exact integer and floating portions in hosted V8.
82 independent direct root-evaluation comparisons with the integral
(max error below $7.2\cdot10^{-9}$); 69 exact BigInt Bareiss
determinants of scaled cyclic multiplication, compared to the direct
evaluation after conversion; five independent FFT/direct controls.
Six FFT diagnostics through $2^{18}$ put
$(\log n)^2(1-H_n R_n)$ in $[0.4115,0.4635]$, approaching its
predicted limit $1/2$. Thirteen small odd prime towers give exploratory
checks of the primitive estimate (not monotone convergence).
Floating-point comparisons are not interval certificates.

Lean, cache, unit tests, and repository verifier **not run**.
First formal obligation: the telescoping interpolation on roots of
unity, including absolute summability. Next commands:
lake exe cache get; python3 -m unittest discover -s tests;
python3 scripts/verify.py.

The real gap below $1/H_n$ is not an arithmetic gap: positive rational
squares with unbounded denominators are dense, and clearing the
known lcm denominator magnifies rather than preserves this gap.
A viable next step for this approach must give an independent
restriction on the square numerator/denominator or on the odd
valuations of the primitive norm, coupled with an argument excluding
cancellation in the full norm. See #62 for why primitive parity
isolation cannot simply be assumed. The original pointwise
nonsquareness obligation remains open.
