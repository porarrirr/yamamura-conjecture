# A pointwise high band with a large simple, nonrational core

[Parent #1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
Follow-up to the degree-adaptive unit criterion of
[#592](https://github.com/porarrirr/yamamura-conjecture/pull/592).
The target, selected route and proof graph are unchanged. This produces
a **pointwise choice of band with controlled exceptions**, not a
pointwise choice of negative unit.

## The band is available at every sufficiently large square

Let \(n=s^2\) be an odd square and take an odd prime \(p=s+h>s\) with
\(2h\le p\). At depth one, put \(b=\lfloor n/p\rfloor\) and \(t=p-1-b\).
Then
\[
 b=p-2h+\lfloor h^2/p\rfloor,\qquad
 t=2h-1-\lfloor h^2/p\rfloor,\qquad h\le t<2h .
\]
Take \(2\le b<p\). If \(H_b(X)=\sum_{j=1}^b X^j/j\) and
\(L_p(X)=H_{p-1}(X)\) in \(\mathbb F_p[X]\), then
\(L_p(X)=-X^p L_p(X^{-1})\), hence
\[
 H_b(X)=X^p\{H_t(X^{-1})-L_p(X^{-1})\},\qquad
 Q_t(Y)=Y^{-t-1}(L_p(Y)-H_t(Y)).
\]
The roots of \(Q_t\), with multiplicities, are the reciprocals of the
roots of the forward harmonic \(K_b=bH_b/X\), and
\(\deg Q_t=b-1=p-t-2\). Since \(n-1\) is even,
\(S_n(Y^{-1})=Y^{1-n}S_n(Y)\) shows that the norm of \(S_n\)
on either set of roots has the same squareclass when nonzero. The
factor \(b^{1-n}\) relating this norm to
\(\operatorname{Res}(S_n,pF_n)\bmod p\) is also a square. A negative
unit therefore certifies the nonsquareness of the **actual** discriminant.
Here \(S_j(X)=\sum_{i=0}^{j-1}X^i\).

The [Baker–Harman–Pintz interval theorem](https://doi.org/10.1112/plms/83.3.532)
gives \(0<h=O(s^{21/40})\) for every sufficiently large \(s\);
to insist on a strict upper prime apply the backward interval
theorem at \(s+2s^{21/40}\). No assertion about which congruence class
or split type that prime has is needed.

## Elementary companion bound and multiplicities

The actual reciprocal polynomial satisfies
\[
 XQ_t'+(t+1)Q_t=S_b,\qquad S_b=(X^b-1)/(X-1).
\]
All roots are nonzero. Its repeated roots are exactly the common
roots of \(Q_t\) and \(S_b\), each of multiplicity two: \(S_b\) is
separable since \(b<p\), and differentiation of this identity gives
\(aQ_t''(a)=S_b'(a)\ne0\) at a double root. Such a root satisfies
\(a^b=1\) and consequently \(a^p=a^{t+1}\).

For an elementary fixed-root estimate, let \(r\) be the number of
distinct roots of \(Q_t\) in \(\mathbb F_p\). Let
\(J=\gcd(Q_t,X^{p-1}-1)\), \(R=Q_t/J\),
\(C=(X^{p-1}-1)/J\). At any such root \(a\ne1\) one has
\(J'(a)C(a)=-a^{-1}\) and \(J'(a)R(a)=a^{-1}S_b(a)\).
Since \(a^b=a^{-t}\), \(S_b(a)=-a^{-t}S_t(a)\), so
\[
 (CS_t-RX^t)(a)=0 .
\]
This companion polynomial has degree exactly \(p+t-2-r\) for \(t\ge1\):
its other term has degree \(p-2-r\). It has at least \(r-1\) distinct
roots. Thus \(2r+1\le p+t\), without assuming separability of \(Q_t\).
At most \(\gcd(p-1,b)-1\le t-1\) of these roots are double.
For \(p>5t+1\), full splitting (even counting multiplicities) is
already impossible by this elementary argument.

## Stronger Stepanov bound on arbitrary specified Frobenius graphs

**Lemma.** For \(H\in\mathbb F_p[X]\), \(\deg H\le t<p-1\), and a
rational function \(T=P/D\in\mathbb F_p(X)\) represented with
\(\deg P,\deg D\le k\), the number of distinct elements
\(a\in\overline{\mathbb F}_p\), \(a(a-1)D(a)\ne0\), satisfying
\[
 L_p(a)=H(a),\qquad a^p=T(a)
\]
is at most
\[
 O\!\left(p^{2/3}(k+1)^{1/3}+\sqrt{p(t+k+1)}\right).
\]
The constant is absolute. This adapts the finite-log Stepanov method
of [Heath-Brown and Mit'kin](https://ora.ox.ac.uk/objects/uuid%3A588049e1-2c7e-459c-a637-1e2c46dd0c94/files/m9bce7db900880b619ff55a6883c372a1)
to a moving polynomial perturbation and a specified rational
Frobenius graph over the algebraic closure.

**Nonvanishing.** If \(F(X,Y)\ne0\) has bidegree \(< (A,B)\)
with \(AB<p\), then \(F(X,L_p(X))\not\equiv0\bmod X^p\).
For completeness use the formal substitution \(X=1-\exp(-U)\)
modulo \(U^p\); coefficients in degrees below \(p\) reduce from
\(p\)-integral rational numbers, and
\(L_p(1-\exp(-U))=U\bmod U^p\). After triangular change of basis the
result has the form \(\sum_{0\le i<A} P_i(U)\exp(-iU)\) with
\(\deg P_i<B\) and some \(P_i\ne0\). The first \(AB\) derivatives at 0
are independent linear functionals on these coefficients: the
transpose matrix is evaluation of derivatives of orders \(0,\ldots,B-1\)
at \(0,-1,\ldots,-(A-1)\) on polynomials of degree \(<AB\).
That jet map is invertible, since vanishing would give \(A\)
distinct roots each of order at least \(B\), where all factorials
are invertible. Thus the substitution cannot vanish modulo \(U^p\).
For \(\Phi(X,Y,Z)\ne0\) of individual degrees \(<(A,B,C)\), take out
the smallest common power of \(Z\), then reduce
\(\Phi(X,L_p(X),X^p)\) modulo \(X^p\). The preceding rectangular
statement proves the resulting univariate polynomial is nonzero.

**Vanishing at targets.** Write \(a_0(X)=X(X-1)\) and use
\[
 {\cal D}=a_0(X)\partial_X+(Z-X)\partial_Y,\qquad
 a_0 L_p'=X^p-X .
\]
On \(\Psi(X)=\Phi(X,L_p(X),X^p)\), the operator corresponds to
\(a_0\,d/dX\). After \(i\) iterations the total degree in \(X,Z\)
is at most \(A+C+i-2\), the \(Z\)-degree at most \(C+i-1\), and
the \(Y\)-degree less than \(B\). Specialize \(Y=H(X)\), \(Z=P(X)/D(X)\)
and clear \(D^{C+i-1}\). The resulting polynomial has degree at most
\(A+C+i-2+t(B-1)+k(C+i-1)\). Making these polynomials
identically zero for \(0\le i<M\) requires at most
\[
 M\{A+tB+(k+1)(C+M)\}
\]
homogeneous linear equations. If fewer than \(ABC\), choose a
nonzero \(\Phi\). For \(M<p\), each target is then a zero of order
at least \(M\) of \(\Psi\) (the local derivative operator has unit
leading coefficient away from 0 and 1). Since
\(\deg\Psi\le A+p(B+C)\), this bounds the number of targets.

**Parameters.** Let
\[
 B=C=\left\lfloor\frac14\min\bigl((p/(k+1))^{1/3},
                     \sqrt{p/(t+k+1)}\bigr)\right\rfloor,\quad
 A=\lfloor p/(2B)\rfloor,\quad M=\lfloor B^2/4\rfloor .
\]
When \(B<3\) the trivial degree bound gives the claimed estimate
with an absolute constant. Otherwise \(AB<p,\ 0<M<p\) and
\(tB+(k+1)(B+M)\le A\) by
\((k+1)B^3\le p/64\), \((t+k+1)B^2\le p/16\).
The number of conditions is at most \(2AM<AB^2\).
Here \(M\ge B^2/8\) and \(\deg\Psi\le 3pB\), so
\(\deg\Psi/M\le24p/B\). Since \(B\) is at least one eighth of
the minimum in its definition before multiplying by \(1/4\),
192 times the larger term in the bound suffices (and covers the
trivial small-\(B\) case).

## Pointwise consequences at the selected primes

1. Apply the lemma to \(H_t\) and \(T=X\): the fixed roots number
   \(O(p^{2/3}+\sqrt{p(t+1)})\), including the at most two omitted
   endpoints after adding a constant.
2. Apply it to \(T=X^{t+1}\): the number of double roots is
   \(O(p^{2/3}(t+2)^{1/3})\). This step counts roots in the
   algebraic closure and is essential: doubling could otherwise hide
   a large nonrational portion from the squareclass.
3. Any root of order dividing \(s\) satisfies \(a^p=a^h\). The
   lemma with \(T=X^h\) bounds these roots by
   \(O(p^{2/3}(t+h+1)^{1/3})\) here. It says nothing comparable
   about all roots of order dividing \(s^2\).

Together, for every sufficiently large odd square degree there is a
near-root prime, and at **any** such prime with \(h=O(s^{21/40})\) all but
\(O(p^{101/120})\) roots of the actual harmonic band are simple,
nonrational and of order not dividing \(s\). Counts may be taken with
multiplicity, since double roots add at most a factor of two to the
errors. This is an unconditional moving-band statement, not a
finite bank of low-band tests.

## Isolate the five short symmetry packets exactly

Let \(T\) be one of \(1-X,1/X,1/(1-X),(X-1)/X,X/(X-1)\).
The finite-log transformation law \(L_p(T(X))=U(X)^p L_p(X)\)
has \(U=1,-1/X,-1/(1-X),-1/X,-1/(1-X)\), respectively; use the
reflection \(L_p(1-X)=L_p(X)\), which follows by reducing the
integral polynomial \((1-X^p-(1-X)^p)/p\), and the inversion already
stated.
For \(a^p=T(a)\) and \(Q_t(a)=0\), the short obstruction is
\[
 H_t(T(a))-U(T(a))H_t(a)=0 .
\]
Clear denominators. For reflection the degree is \(t\) for odd \(t\)
and \(t-1\) for even \(t\) (leading nonzero coefficient
\(-(t+1)/(t-1)\) in the even case). Each of the other four has
degree at most \(2t+1\) and is nonzero, by examining the pole of
\(H_t(T(X))\) or direct leading/constant coefficients. In the order
listed after reflection, valid clearings are
\(X^t,\ X(1-X)^t,\ (X-1)X^t,\ (X-1)^t\); the last three
give a nonzero endpoint value at \(X=1,0,1\) respectively. So all
five packets together contain at most \(9t+4\) distinct roots away
from 0,1. They can be extracted by gcd with \(X^pD-P\), or by
intersecting that Frobenius equation with the short obstruction first.
A Frobenius orbit in such a packet is stable since \(T\) is over
\(\mathbb F_p\), and \(a^n=T^2(a)\,T(a)^{-2h}a^{h^2}\) on it.
Hence the actual unit contribution can be computed on the small
packet, separately from the remaining roots. Neither sign of the
complement is forced by knowing these packets.

One separate nonzero case: if \(s\) is prime and \(h\) is primitive
modulo \(s\), a common nontrivial root of \(K_b\) and \(S_{s^2}\)
would have order \(s\) or \(s^2\), hence residue degree at least
\(\operatorname{ord}_s(p)=s-1\). But \(b\le s-1\), so no such
factor can occur. This does not ensure a negative unit or the
existence of such a near-root prime at every prescribed prime \(s\).

## Verification and first remaining obligation

`python3 Yamamura/Research/check_near_root_reciprocal_tail.py --bound 100`
uses Python 3.12.16 and SymPy 1.14.0. It checks finite-log identities,
the moving derivatives, short obstructions, auxiliary linear
conditions and nonzero products, and compares both reciprocal
and forward full-unit computations on actual strict-Q3 degrees.
The end of each row gives split and five short packet signs, followed
by the complementary sign. See the companion failure note for exact
positive as well as negative controls. The Lean module checks the
tail differential, its derivative at a double root, companion
elimination and degree count, near-root arithmetic, and the parameter
budget. The field counting, analytic parameter linkage, and
application to the discriminant are written proofs, not a Lean endpoint.

The first unresolved obligation is to force a negative actual unit at
at least one prime at every prescribed degree, or derive an odd
valuation by a different argument. The pointwise prime and the
large core are now guaranteed; no uniform parity of the core or
nonzero condition on the whole band has been established.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.NearRootReciprocalTail` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.NearRootReciprocalTail` compiles under Lean 4.36 and is kernel-checked: the tail differential and its differentiated form, companion root count `2r+1 ≤ p+t`, band algebra, parameter budget, and Euler controls. Registered as graph node `near-root-reciprocal-tail-input`. The Stepanov bound, field/analytic linkage, and sign selection remain unformalized.
