# An exact nonzero certificate for opposite-label content

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7565122460)),
#465/#476/#478/#479/#480. Mathematical research, exploration.
This is an integer upper support for the **actual** off-diagonal
content, complementary to the reciprocal diagonal budget. It does
not show that the upper support has the needed quadratic sign.

## 1. One primitive, oriented trace pencil

Let \(n=q^{2a}\) be in the hard third dyadic quartile, with prime
\(q\equiv3\bmod4\), and \(a\ge1\). Set \(N=(n-1)/2\), an even
integer, \(\delta=\sqrt{-q}\) in the quadratic cyclotomic field
\(E\), and \(A=LF_n\), \(L=\operatorname{lcm}(1,\ldots,n)\).
Use the actual trace jet of #478, with \(m=(n+1)/2\):
\[
 Y=X+X^{-1},\qquad P(Y)=X^{-m}(A+B),\qquad
 U D(Y)=X^{-m}(B-A),\quad B=X^{n+1}A(X^{-1}),\ U=X-X^{-1}.
\]
For each \(d=q^j\) and each real trace embedding choose the lift
\(z\) preserving the fixed embedding of \(E\); the other lift is
\(z^{-1}\), and changes the sign of \(\delta\). Thus
\(\lambda=\delta(z-z^{-1})\) is an algebraic integer in the real
subfield \(K_d^+\). There is exactly one chosen root for each
real trace (there are \(N\) altogether). The polynomial
\[
 \mathcal C(T)=\prod_{\text{chosen }z}
     \bigl(P(y)+T\lambda D(y)\bigr),\quad y=z+z^{-1}
\]
is integral, by the real-field norm on each conductor. Let
\(h=\operatorname{cont}\mathcal C\), and \(\mathcal C_0=\mathcal C/h\).
For \(p\nmid2q\), Gauss content gives \(v_p(h)=v_p(J)\), where
\(J\) is the exact reciprocal diagonal index in #478: \(\lambda\)
is a \(p\)-unit at every trace. Evaluating \(\mathcal C\) at
\(\pm1/\delta\) gives the actual conjugate relative norms of
\(A\), scaled by \(2^N\) and a root-of-unity unit (the powers
of \(z\) in the trace formulas). Hence at any split odd \(p\ne q\)
its remaining opposite-label content is exactly the common depth
of the two specializations of \(\mathcal C_0\).

Write \(\mathcal C_0(T)=E_0(T^2)+T O_0(T^2)\).
The integer \(\mathscr H=|\operatorname{Res}_{\mathrm{pad}}(E_0,O_0)|\)
uses degree slots \(N/2,N/2-1\) even if the odd part drops
degree: equivalently multiply the usual resultant by the
leading coefficient of \(E_0\) to the missing degree.
For any factorization \(\mathcal C_0=u\prod_i(a_i+b_iT)\)
the absolute value of this determinant, up to sign, is
\[
                  u^{N-1}\prod_{i<j}(a_i b_j+a_j b_i).
\]
For generic coefficients this follows by computing
\(\operatorname{Res}(\mathcal C_0(T),\mathcal C_0(-T))\) in two
ways. The ordered root-pair product separates its diagonal
factor \(2^N\mathcal C_0(0)\operatorname{lc}(\mathcal C_0)\) and
the square of the displayed product. Subtracting the first
polynomial from the second instead gives \(-2T O_0(T^2)\);
the remaining resultant has the square of
\(\operatorname{Res}(E_0,O_0)\), by substituting \(T^2\).
The polynomial identity extends with the fixed degree slots.
Only valuations or absolute values are used.

## 2. The actual dyadic polynomial guarantees nonzero support index

Write \(M=2^{\lfloor\log_2 n\rfloor}\), \(w=z^{M/4}\), and
\(\tau=w+w^{-1}\). In this quartile \(M\ge8\), and modulo 8
in a completion over 2 the only nonzero coefficients of
\(A/(L/M)\) are at \(M/4,M/2,3M/4,M,5M/4,3M/2\).
Dividing by \(z^M\) gives
\[
 1+2(w^{-2}+3w^2)+4(w^{-3}+w^{-1}+w).
\]
This is a unit. Subtract the inverted expression and then
divide; for \(b(z)=B(z)/A(z)\) the exact result is
\[
 b(z)\equiv z^{1-2M}
    \left(1+4(w^2+w^{-2}+w^3+w^{-3})\right)\pmod8.
\]
The expression inside the multiple of 4 reduces in
characteristic 2 to \((\bar\tau+1)^3+1\). The residue field
of the real cyclotomic subfield has **odd** degree over
\(\mathbb F_2\), because \([K_n^+:\mathbb Q]\) is odd when
\(q\equiv3\bmod4\). Cubing is injective there.
Distinct real traces remain distinct after reduction
and the power \(M/4\); nonidentity traces \(\bar\tau\)
are nonzero.

In particular \(b(z)\ne-1,1\). If its leading root of
unity does not reduce to 1 this follows modulo 2. Otherwise
the leading root of unity is exactly 1, so the lift is
1 modulo 4 and not 1 modulo 8, by the nonzero cubic digit.
Also for distinct chosen traces \(b(z)b(z')\ne1\):
either the leading root of unity is not 1 and this follows
modulo 2, or it is 1 and the two unequal cubic digits show
the product is not 1 modulo 8. Consequently all factors
of \(\mathcal C\) have nonzero constant and linear coefficients
and no two roots of \(\mathcal C\) are opposite. Indeed
\[
 P(y_i)\lambda_jD(y_j)+P(y_j)\lambda_iD(y_i)
 =2\delta z_i^{-m}z_j^{-m}A(z_i)A(z_j)
        [b(z_i)b(z_j)-1].
\]
In particular the padded even/odd resultant \(\mathscr H\) is a
**nonzero integer at every degree in the stated regime**.
This proof uses the actual dyadic harmonic coefficients,
not a generic transversality assumption.

The same computation gives the exact **forced dyadic factor**.
Set \(d_0=\gcd(n,2M-1)\) and \(k=(d_0-1)/2\). At each trace
of conductor dividing \(d_0\), the pencil content at 2 is
exactly 1 in valuation (because \(1+b\) has valuation 1).
At every other trace it is zero. For chosen \(z_i,z_j\) of
the same order \(q^j\), their product still has that order:
their exponents have the same quadratic character, and
\(-1\) is a nonresidue modulo \(q\), so the exponents cannot
sum to zero modulo \(q\). For distinct orders the product
has the larger order. Thus the leading root of unity in a
pair is 1 exactly when both conductors divide \(d_0\).
The unnormalized pair sum has valuation 3 for two such
traces and 1 otherwise. Subtracting the product content gives
\[
                   \boxed{\quad v_2(\mathscr H)
                    = \binom{k}{2}+\binom{N-k}{2}.\quad}
\]
One can strip this whole power without any factorization.

## 3. The actual off-diagonal content divides this index

Fix \(p\nmid2q\). If \(p\) is inert in \(E\), all the
quadratic content lies in \(J\) by #478, so there is
nothing to bound. Otherwise normalize each trace pencil
by its local \(p^{r_i}\), \(r_i=\min(v(P_i),v(D_i))\).
The product after normalization differs from \(\mathcal C_0\)
only by a \(p\)-adic unit. No normalized pencil vanishes at
both \(+1/\delta\) and \(-1/\delta\) modulo \(p\),
because these parameters are distinct and \(V_i=\lambda_i\)
is a unit. If it vanishes at one, its linear coefficient
is a unit. Set the two specialized valuations to \(a_i,b_i\)
after normalization; at most one of \(a_i,b_i\) is positive.
If \(a_i>0\), \(b_j>0\), the two distinct roots of these
normalized pencils lie near opposite parameters; their sum
has depth at least \(\min(a_i,b_j)\). Thus
\[
 v_p(\mathscr H)\ \ge\ \sum_{i,j}\min(a_i,b_j)\
      \ge\ \min\bigl(\sum_i a_i,\sum_j b_j\bigr)
      \ =\ v_p(g/J).
\]
The elementary middle inequality follows by summing
\(\min(u,v+w)\le\min(u,v)+\min(u,w)\) twice.
Every trace in this split case lies in a Frobenius orbit
whose length is a multiple of \(f=\operatorname{ord}_q(p)\),
so factor \(f\) out of the two lists of depths. Applying
the same inequality to the reduced lists yields the stronger
\(v_p(\mathscr H)\ge f v_p(g/J)\).
If both opposite lists are nonempty, the contribution is
at least \(f^2\) (one full orbit in each), without an
assumption about the relative sizes of their depths.
In particular an exponent-one \(\mathscr H\) prime can only
support the off-diagonal content if it splits completely
at the bottom conductor.

Combining this with the reciprocal diagonal budget gives
two exact factorization-free upper supports of different
types, a half-degree discriminant for \(J\) and this nonzero
padded resultant for \(g/J\). They are not equalities with
\(g\) and need not have its signed quadratic content.

## 4. Synchronized pair pencil: exact support, not just an upper bound

The preceding upper index may contain sums of opposite roots of
the pencil at the *wrong parameter*. This excess can be removed
from the **support** without factoring the actual norm. For each
unordered pair define
\[
 H_{ij}=a_i b_j+a_j b_i,\qquad
 K_{ij}=q a_i a_j-b_i b_j,\qquad
 W(t)=u^{N-1}\prod_{i<j}(H_{ij}+tK_{ij}),\quad
 I=\operatorname{cont}W .
\]
These expressions are invariant under rescaling the individual
linear factors with the compensating change of \(u\). They define
an integer coefficient polynomial: locally at each prime use
the normalized factorization of \(\mathcal C_0\) into integral
primitive linear factors in a splitting field and unit \(u\);
the coefficients are rational by symmetry and integral at every
prime. Equivalently this is the square root (up to sign) of the
exact resultant quotient below. In particular \(W(0)\ne0\).

For \(p\ne2,q\) split in \(E\), set
\(L_i^\pm=a_i\pm b_i/\delta\) in the normalized local factors.
Then
\[
 (H_{ij},K_{ij})=
   (L_i^+L_j^+,L_i^-L_j^-)
\]
as local coefficient ideals: use the sum/difference and that
2, \(q\), and \(\delta\) are units. The valuation of each
pair content is **exactly** the minimum of the two depths
if the two traces carry opposite signs, and zero otherwise.
At an inert prime these products are all units after
normalization, since the trace residue fields have odd
degree while \(E\) has degree two at that prime; neither
parameter belongs to the trace residue field. Thus away
\(2,q\) we obtain
\[
 \boxed{\quad p\mid I\ \Longleftrightarrow\ p\mid g/J,\qquad
       f v_p(g/J)\le v_p(I)
       =\sum_{\text{opposite }i,j}\min(a_i^+,a_j^-)
       \le v_p(\mathscr H)\quad}
\]
at split primes. In the first nonzero range
\(0<v_p(I)<2f^2\), there is necessarily exactly one trace
Frobenius orbit of each sign, both of degree \(f\), and
their minimum depth is 1: a second pair or greater depth
would already cost \(2f^2\), and larger orbit degrees
are multiples of \(f\). Hence \(v_p(g/J)=f\) is odd in
this range. The sum indexes one positive-labelled and
one negative-labelled trace, once per pair. This does not
preserve parity in general: multiplicities on either side
may be larger than one. At 2 the pair value of \(K_{ij}\)
before normalization has valuation 2 if both conductors
divide \(d_0\), and 1 otherwise, from its unit multiple of
\(2(1+b(z_i)b(z_j))\). Therefore
\(v_2(I)=\binom{N-k}{2}\) exactly.

There is a factorization-free recipe with **two ordinary
resultants**. With \(Z\) the slope variable, put
\[
 C_t^\star(Z)=(qtZ-1)^N
       \mathcal C_0\left(\frac{Z+t}{qtZ-1}\right),\qquad
 D_t(Z)=2Z-t(qZ^2-1).
\]
The first expression is an integer polynomial by expansion.
Use degree slots \(N,2\) for the second arguments of the two
resultants, respectively; the padding matters at a specialization
like \(t=0\).
Taking products over the roots of \(\mathcal C_0\) gives
\[
 W(t)^2=\frac{\operatorname{Res}_Z(\mathcal C_0,C_t^\star)}
                   {\operatorname{Res}_Z(\mathcal C_0,D_t)} .
\]
The ordered root pairs supply the numerator; the denominator
is exactly the diagonal contribution including the leading
coefficient squared. The identity holds as polynomials, so
values at zeros of the denominator use the cancelled quotient.
Taking the integer square root of the coefficient gcd of
this quotient gives \(I\), with no factoring of \(\mathcal C_0\)
or of the cyclotomic norm. This is a synchronized support
formula, not the weaker gcd of two independently paired
resultants.

## Exact checks and remaining obligation

Replay `python3 Yamamura/Research/check_oriented_orlando_content.py`
with python-flint 0.9.0 and SymPy 1.14.0. The replay directly
checks the dyadic Laurent identity at ten actual Q3 degrees
including composite \(441\) and \(3249\). It constructs the
integer norm pencil by exact integer resultant interpolation
at actual \(n=49\), with \(v_2(h)=3,\ v_2(\mathscr H)=213\).
A **synthetic nonharmonic** perturbation at the same degree
preserves every coefficient modulo 8 but specifies two
opposite split labels at \(491\) by interpolation. It has
\(v_{491}(g/J)=1,\ v_{491}(h)=0,\ v_{491}(\mathscr H)=1\).
This nonvacuous control does not assert an actual harmonic
collision. In particular six integer evaluations of the synchronized
pair pencil at \(t=0,\ldots,5\), via the resultant quotient,
give gcd with prime-to-\(2q\) part 97 at actual \(n=49\).
That last candidate is inert in \(\mathbb Q(\sqrt{-7})\);
hence these evaluations alone certify **no off-diagonal
content at any prime** for this actual degree (without a
prime bound). This is a check of the mechanism, not a new
proved degree. At the synthetic control the same upper
candidate gcd is \(97\cdot197\cdot491\); the actual
off-diagonal content is exactly 491. Thus finitely many
sampled resultants can leave false candidates even though
the full coefficient content has exact support.
Lean checks the dyadic cubic folding and the
pair/minimum algebra, not the number-field content theorem.

For the original Q3 goal, one still needs a sign or size
restriction on the actual odd parts of these two indices,
or an independent rational witness. In particular a
nonzero determinant is **not** a squarefree or
character-sign assertion; even if its eligible support is
finite for each degree, this is not a uniform exclusion.

## Lean verification status

`Yamamura.Research.OrientedOrlandoContent` compiles under Lean 4.36 and is kernel-checked: dyadic cubic collapse in characteristic 2, pair wedge `2(bd−ac)`, dyadic budget doubling `binom` algebra, finite cross-min budget `min(Σf,Σg) ≤ ΣΣmin` — the opposite-depth support inequality, synchronized pair identity, and Möbius pair identity. Registered as graph node `oriented-orlando-content-input`. Number-field norm proofs, exact v2, and sign control remain unformalized.
