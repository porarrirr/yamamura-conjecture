# Odd-place probes of the quadratic content without full local discriminants

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7653679936).
For a strict-Q3 prime square \(n=q^2\) write
\(k=\mathbb Q(\sqrt D)\), \(D=(-1/q)q\),
\(\eta=(-1+\sqrt D)/2\). Use \(A=L_nF_n\), stationary
resultant \(W\), quadratic norm \(C=a+b\eta\) of the two
packets, and positive content \(g=\gcd(a,b)\) as in
[#807](https://github.com/porarrirr/yamamura-conjecture/pull/807).
The new tests distinguish the two embeddings of \(k\)
at a split \(p\), rather than checking the product \(W\).
They can reject a square even at a prime where \(W\)
is genuinely a local square.

## Why \(g\) and one local component can conflict

If \(W\) is square, [#807](https://github.com/porarrirr/yamamura-conjecture/pull/807)
shows \(C=t\beta^2\), where \(t\) is signed squarefree,
prime to \(q\), with absolute value the squarefree part
of \(g\). Write \(\epsilon\) for its sign: \(\epsilon=+1\)
when \(D>0\) by total positivity, and
\(\epsilon=(g/q)\) when \(D<0\).
Then \(C/g=\epsilon\gamma^2\) for an integral
\(\gamma\in\mathcal O_k\): \(g/|t|\) is an integer
square and the quotient of \(\beta\) by its square
root is integral, as its square is integral.
Thus any nonzero component of \(C/g\bmod p\), for \(p\)
split in \(k\), must have character \((\epsilon/p)\).
In particular, if a component \(C\bmod p\) is nonzero,
\(p\nmid g\) and its character must be
\[
                     \left(\frac{\epsilon g}{p}\right).
                     \tag{1}
\]
Both components can disagree with (1) while their product
is a square at \(p\).

## Lower-degree exact modular reduction

At an odd \(p\ne q\) with \(p\le n\), put
\(P=p^{\lfloor\log_p n\rfloor}\) and \(b=\lfloor n/P\rfloor\).
After removal of an overall nonzero scalar, the reduction
of \(A\) is \(X^P F_b(X^P)\), where
\(F_b(T)=b\sum_{j=1}^bT^{j-1}/j\in\mathbb F_p[T]\) is monic.
The scalar has even total norm exponent, hence square
character; the root monomial contributes one.
For the latter, in each conductor the sum of exponents in
the quadratic half is zero modulo the conductor, by
multiplication by a square distinct from \(1\bmod q\).

For a monic polynomial write
\(F_b^{[q]}(T)=\prod_\alpha(T-\alpha^q)\), counting roots
with multiplicity. For a primitive \(q\)-th root \(x\) the
\(q\) upper roots over it have \(z^q=x\). As \(q\) is odd,
\(\prod_{z^q=x}(z-\alpha)=x-\alpha^q\).
Thus the upper relative norm of the polynomial weight
is exactly \(F_b^{[q]}(x)\). Since \(p\) splits in \(k\),
its residue modulo the conductor is a square, so the
power \(P\) simply permutes each quadratic half in both
packets. The monic factor \(\Psi_\eta\) of \(\Phi_q\)
at the chosen embedding is obtained by
\[
 \Psi_\eta(X)=\gcd\left(\Phi_q(X),
         \sum_{j\in(\mathbb Z/q)^{\times2}}X^j-\bar\eta\right).
\]
Consequently, up to the known nonzero square scalar,
\[
 C\bmod p = \operatorname{Res}(\Psi_\eta,\ F_bF_b^{[q]}).
 \tag{2}
\]
Only the degree-\((q-1)/2\) half factor and two degree-\((b-1)\)
polynomials are needed. One can compute \(F_b^{[q]}\) from
the characteristic polynomial of the \(q\)-th power of
the companion of \(F_b\), even with repeated roots. This
uses no cyclotomic computations of degree \(q(q-1)\) at
the tested prime.

For \(b=1\) both components are automatically square.
For \(b=2\) put \(u=-1/2\bmod p\); the normalized polynomial
factor is \(1-uX\). Let
\(\rho(u)=\prod_j(1-u\zeta_q^j)\) over the chosen half.
Equation (2) gives \(\rho(u)\rho(u^q)\) up to squares.
If \(u^q=u\), this is nonzero and square. If
\(u^q=u^{-1}\ne u\), using inversion in the product and
\(\prod_j\zeta_q^j=1\) gives
\[
 C\sim (-u^{-1})^{(q-1)/2}\,N_{k/\mathbb Q}\rho(u)
       =(-u^{-1})^{(q+1)/2}\quad\bmod p
\]
up to a nonzero square. Here the geometric product over
all nonidentity roots is
\((1-u^q)/(1-u)=-u^{-1}\). Thus this second case has
character \((2/p)\) for \(q\equiv1\bmod4\), and \(+1\)
for \(q\equiv3\bmod4\).
More generally, if the multiset of nonzero roots of
\(F_b\) is preserved by the exponent \(q\), then the
probe is square (or zero). For example it is preserved when
\(q\) agrees with a power of \(p\) modulo
\(\operatorname{lcm}_{1\le e\le b-1}(p^e-1)\).

## Avoid a giant integer half norm when a small collision carrier is known

Let \(J=[T]\operatorname{Res}((X^n-1)/(X-1),A+T)\).
Then \(g\mid\gcd(W,J)\). In fact only tame \(p\) divide \(g\).
Let \(v=v_p(W)\) and \(d_{\max}\) be the largest geometric
contact depth, or zero if there is no contact.
Each term in \(J\) omits one depth, so \(v_p(J)\ge v-d_{\max}\).
If \(p\) splits in \(k\), \(v_p(g)\) is the smaller total
of geometric depths over the two embeddings; this is at
most \(v-d_{\max}\). If \(p\) is inert, \(v_p(g)=v/2\),
and \(d_{\max}\le v/2\) because all geometric contact
orbits have even length. These bounds prove the claim.
The same proof shows \(g\mid W/D_0\), with
\(D_0\) the least denominator of \(A^{-1}\) in the full
integral tame algebra: \(v_p(D_0)=d_{\max}\).
Thus if a multiple \(K\) of \(g\) is small (for instance
a scalar jet gcd), one can compute the half norm modulo
\(K\) and recover \(g\) as \(\gcd(K,a,b)\) without forming
the large integer \(C\). Exact \(\gcd(W,J)\) can still
be expensive; no complexity bound uniform in \(q\) follows.

## Actual strict-Q3 separation

At \(q=29\), \(n=841\), the checker obtains \(g=1\) by exact
nested polynomial products, without factoring \(W\).
The real quadratic field has \(p=13\) split, and the
local band is \(b=4\) with \(P=169\). Both components
of the actual \(C\) are \(11\bmod13\), nonsquare.
Their product is \(4\bmod13\), nonzero square, so
the *rational* local determinant is a square at 13.
Under a square rational determinant, (1) would require
both characters to be \(+1\), since \(g=1\) and \(C\)
is totally positive. This rejects the global square
hypothesis, although \((q/g)=+1\) and \(g\equiv1\bmod4\)
both pass and the modulo-8 refinement does not apply
(2 is inert in the real quadratic field).
This is a new certificate for a known nonsquare degree,
not a claim of arbitrary-degree coverage.

Replay `python3 Yamamura/Research/check_quadratic_content_low_band_probes.py`.
It compares (2) to direct independent two-packet modular
products and calculates the exact integer content at 29.
Lean checks the depth inequalities and reciprocal factor
identity; the norm compression and squareclass argument
are mathematical proofs above. Remaining: show uniform
incompatibility between the global content and one of the
odd-place probes, or combine them with the Hasse/reciprocity
words to isolate an odd rational valuation.
