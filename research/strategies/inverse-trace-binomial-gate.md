# Polynomial gate and two-digit angular transport for reciprocal critical values

Refs #1, #657, #671, #674, #675, #677. Mathematical research. These are
pointwise criteria and identities, not existence of a prime or a final
result. We do not alter the selected route, target or verifier.

## A midpoint binomial polynomial, valid in every residue degree

Let \(p>n\ge3\), \(n\) odd, and \(x\ne1\) be \(n\)-torsion in an unramified
extension at \(p\). Statements about both \(x\) and \(x^{-1}\) do not assume
that their Frobenius orbits are the same. Put \(S=x^p\), \(T=x+x^{-1}\),
\(Y=T-2\), \(h=(p-1)/2\), and
\[
 R(x)=\frac{(1-x)^p}{1-x^p},\qquad
 \lambda(x)=\frac{1-R(x)}p,\qquad
 \Lambda(x)=\lambda(x)+\frac p2\lambda(x)^2\pmod {p^2}.
\]
The two inverse arguments have the same \(R,\lambda,\Lambda\), because
\((1-x^{-1})=-(1-x)/x\) and \(p\) is odd. This descends to the midpoint
even when Frobenius itself is not inversion.

For any unit \(x\) with \(x, x^p\ne1\bmod p\), \(R\) is given by the **exact**
one-variable polynomial formula
\[
 Q_p(Y)=\sum_{j=1}^{h}\frac{\binom{p-j}{j}}{p-j}Y^{h-j}
 \in\mathbb Z[Y],\qquad
 R(x)=\frac{Y^h}{Y^h+pQ_p(Y)},\qquad
 \lambda(x)=\frac{Q_p(Y)}{Y^h+pQ_p(Y)} .
\]
To prove this choose any \(u^2=x\) in an extension and \(v=u-u^{-1}\).
The Lucas polynomials \(D_r(v)=u^r+(-u^{-1})^r\) satisfy
\(D_0=2,D_1=v,D_r=vD_{r-1}+D_{r-2}\).
The coefficient of \(v^{r-2j}\) for \(r>0\) is
\(\binom{r-j}{j}+\binom{r-j-1}{j-1}
 =\frac r{r-j}\binom{r-j}{j}\) (Pascal induction, with the constant
endpoint for even \(r\)). For \(r=p\), every nonleading coefficient
is divisible by \(p\). Since \(v^2=Y\) and
\(R=v^p/(u^p-u^{-p})\), the formula follows and does not require the
square root in the computational field. It also proves
\(C_p(T)-2=Y(Y^h+pQ_p(Y))^2\) for \(C_r(T)=x^r+x^{-r}\).

In particular, over the residue field one can use
\[
 \lambda(x)\equiv\sum_{j=1}^{h}
 \frac{(-1)^{j+1}}{2j}\binom{2j}{j}\,(T-2)^{-j}.
\]
Here \(\binom{p-j}{j}/(p-j)\equiv
(-1)^{j+1}\binom{2j-1}{j}/j\bmod p\). Both expressions are
legitimate even when \(T\) has arbitrary residue degree.

## Exact first-level gate using only two polynomials in the trace

Let \(g=p-n\) (even), \(v=g/2\), \(H=H_{g-1,1}\), with
\(H_{a,r}(X)=\sum_{1\le j\le a}X^j/j^r\).
By tail reindexing,
\[
 F_n(x)\equiv1+S H(x^{-1})+(1-S)\lambda(x)\pmod p .
\]
At \(T\) put \(U=(1+S H(x^{-1}))/(1-S)\).
The two reciprocal values vanish iff \(U=U^\iota=-\lambda\bmod p\),
where \(\iota\) swaps \(x,x^{-1}\), whether or not this is a field
automorphism. The first equality gives #657's short gate
\[
 P_g(T)=C_v(T)+2/v+
       \sum_{j=1}^{v-1}(1/(v+j)+1/(v-j))C_j(T)=0\bmod p.
\]
Indeed \(x^vP_g=F_{g-1}(x)+S F_{g-1}(x^{-1})\) and \(S=x^g\).

The remaining lift gate is genuinely independent of this residue gate.
Define
\[
 Z_g=C_g-2+\sum_{j=1}^{g-1}(1/j-1/(g-j))C_j.
\]
It is \( (U+U^\iota)(C_g-2)\) mod \(p\), by direct cross-multiplication.
On the first gate, the second equality is therefore equivalent to
\[
 (T-2)^p-(C_g(T)-2)=p Z_g(T)\pmod {p^2}
\]
at the **actual torsion lift**. In fact the left divided by \(C_g-2\)
is \(R^2-1\), with \(R=1-p\lambda\). Using the binomial polynomial
gives an exact version that needs no individual lift:
\[
 G_{n,p}=\gcd_{\mathbb F_p[T]}
 \bigl(B_n,\ P_g,\ 2(T-2)^{h+1}Q_p(T-2)+Z_g\bigr),
\quad B_n=1+\sum_{j=1}^{(n-1)/2} C_j .
\]
The roots of \(G_{n,p}\) are precisely the trace values of reciprocal
stationary pairs; this includes pairs in different Frobenius orbits,
e.g. fully split pairs. Its degree counts the selected inverse pairs.
After the first gcd, the last test can be performed entirely in that
short quotient. The first gcd itself can be computed using
\(C_n-2=(T-2)B_n^2\), squarefree reduction, and removal of \(T-2\).
For actual strict-Q3 \(n=25\), at \(p=199\) the sole short-gate
candidate has **primitive order 25** and is removed by the second gate;
at \(p=89\) the analogous candidate has order 5 and is also removed.
Independent resultant replays give nonsquare full units 95 and 54,
respectively. This is not a new degree or prime-existence theorem.

For a single inverse-stable orbit of degree \(2e\), \(T\) is in the
degree-\(e\) midpoint field \(L\). The scalar norm-only variant follows
from
\[
 \prod_{j=0}^{e-1}R(x^{p^j})^2=N_{L/\mathbb Q_p}(T-2)^{p-1},
 \qquad
 \operatorname{Tr}_{L/\mathbb Q_p}\lambda
 \equiv -\tfrac12 q_p(N_{L/\mathbb Q_p}(T-2))\pmod p .
\]
The product telescopes using \(R^2=(T-2)^p/(x^p+x^{-p}-2)\).
It is only a necessary trace condition, not same-place equality in
\(L\). In the actual \(n=13,p=31\) orbit defined by
\(X^4+22X^3+27X^2+22X+1\), the symmetric coordinate of
\(F_n/(1-X^p)\) has rational trace zero but is nonzero in the midpoint.
The short gate also fails there; this example is not a false positive
for the conjunction of the short gate and rational trace test.

## Full two-digit reconstruction without a finite dilogarithm

Use #677's Mirimanoff identity and binomial coefficient expansion.
They apply whether or not \(w^p=w^{-1}\) and give
\[
 L_1(w)\equiv(1-w^p)\Lambda(w)+
          p\,w^p\ell_2(w)/(1-w^p)\pmod {p^2},
 \quad L_1=\sum_{j=1}^{p-1}X^j/j .
\]
Inversion sends \(\ell_2(w)\) to \(w^{-p}\ell_2(w)\) mod \(p\).
Writing \([f](x)=f(x)+f(x^{-1})\) for an inversion sum (not necessarily
a field trace), the finite-dilogarithm correction cancels exactly in
\([X^{-p}L_1](w)\). By reflection of the truncated tail this proves
\[
 B=[X^{-p} F_n](x)
 \equiv C_g(T)+(C_g(T)-2)\Lambda(x)
       +[H_{g-1,1}](x)+p[H_{g-1,2}](x)\pmod {p^2}.
\]

For an **independent** projection take \(z^2=x\) with \(z\) odd-order,
\(w=z^{-p}\), \(t=w+w^{-1}\). Set
\(E(X)=H_{n,1}(X)-H_{h,1}(X)\) (a signed tail).
The exact identity \(H_{h,1}(x)=L_1(z)+L_1(-z)\) means that the two
dilogarithm terms have opposite weights in the projection by \(w\);
both cancel. Hence
\[
 A=wF_n(x)+w^{-1}F_n(x^{-1})\equiv
 t+(t-2)\Lambda(z)+(t+2)\Lambda(-z)
       +wE(x)+w^{-1}E(x^{-1})\pmod {p^2}.
\]
The weights in \(B\) are \(w^2,w^{-2}\). Since \(w^2\ne1\bmod p\),
\[
 F_n(x)=\frac{B-w^{-1}A}{w^2-1}\pmod{p^2},\qquad
 F_n(x^{-1})=\frac{B-wA}{w^{-2}-1}\pmod{p^2}.
\]
This works at **every \(p>n\)**, for all Frobenius degrees, paired or
unpaired, with no \(p=2n-1\) condition. For inverse-stable orbits,
taking the quadratic norm of the recovered first nonzero digits gives
the angular unit at depth one. The case of both digits vanishing is
detected, not resolved, and a full discriminant witness still requires
the complement of the critical packet. No extrapolation to a third
digit is made.

## Verification and next obligation

    python3 Yamamura/Research/check_inverse_trace_binomial_gate.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The exact checker works in explicit unramified quotients with independent
Teich lifts, evaluates the raw truncation both ways, compares the
polynomial gcd to a direct reciprocal gcd, and checks the absolute
midpoint trace formula. It also checks a concrete degree-four
projection example. Lean checks cancellation, the first descent gate,
the squared ratio and the independent projections' reconstruction.
The binomial and finite-polylogarithm linkage is written mathematics.

First gap: use these arithmetic constraints to exclude actual marked
paired support or force one surviving angular/valuation witness at
every prescribed Q3 prime-square degree. The exact local classification
through two digits does not supply that existence theorem.
