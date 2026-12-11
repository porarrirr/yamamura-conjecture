# Two-coordinate angular test and local index thresholds

Refs #1, #495, #661, #671, #673. Actual truncated logarithm, exploration.
No claim of a uniform witness, and no target or route change.

## A constant-free gate for actual inert angular witnesses

Write \(n=2m-1\ge3\), \(N=2m\), \(S=F_n'\). Use #673's \(P,B\):
\(X^mP(X+X^{-1})=F_n(X)+X^{n+1}F_n(1/X)\) and
\(X^{m-1}B(X+X^{-1})=S(X)\).
Let \(\alpha\ne1\) be \(n\)-torsion at an odd \(p\nmid n\), with an
inverse-stable Frobenius orbit of length \(2e\). It lies in the unramified
quadratic extension of its trace field \(K=\mathbb Q_p(\tau)\), where
\(\tau=\alpha+\alpha^{-1}\), \([K:\mathbb Q_p]=e\). Put
\(y=\alpha-\alpha^{-1}\), \(z^2=\alpha\) with \(z\) of odd order, and
\(s=z+z^{-1}\). Thus \(s\in K^\times\), \(s^2=\tau+2\), and
\(y^2=\tau^2-4=\eta\) is a nonsquare unit of \(K\).

For any \(p\)-power \(M\) clearing the denominators of \(F_n\), put
\(a=MP(\tau)/2,\ b=MP'(\tau)/N\). The identity
\[
 MF_n(\alpha)/z=a-yb
\]
uses \(\alpha^m=z\), which holds because \(z^n=1\). It proves integrality
of \(a,b\) by taking the invariant and anti-invariant parts, even when
\(p\mid N\). The common stationary depth is
\(d=\min(v(a),v(b))\), without cancellation between these coordinates.
The normalized orbit unit is the norm down from the trace field of
\[
 \bar a^{\,2}-\bar\eta\,\bar b^{\,2},
 \qquad (\bar a,\bar b)=(p^{-d}a,p^{-d}b)\bmod p .
\]
In the \(a\)-dominant case it is square. In the \(b\)-dominant case its
character is \(-\chi_p(-1)^e\), because finite-field norm preserves the
quadratic character. The tie requires both actual digits. This works
at arbitrary depth, including below-degree tame centers, but does not
account for separate wild factors there.

Define \(I(T)=mP(T)-(T+2)P'(T)\). The anti-coordinate
\(i=a-(\tau+2)b=MI(\tau)/N\) is independent of the constant coefficient:
indeed \(MF_n(\alpha)-MF_n(\alpha^{-1})=(z-z^{-1})i\). Equivalently when
shifting the constant, \((a,b)\) changes by a scalar times \((s,1/s)\).
If \(v(i)>d\), then mod \(p\) the norm unit becomes
\[
 (s^2\bar b)^2-(\tau^2-4)\bar b^2=(2s\bar b)^2.
\]
In particular a **nonsquare orbit unit must have \(v(i)=d\)**. No bound
on \(p\), residue degree or lifting depth was used; varying a scalar
shift cannot set this invariant independently.

In the marked inert \(q\equiv7\bmod8\), \(p>q^2\) sector of #661/#673,
\(p\equiv1\bmod4\), and the geometric factor \(D(1)\) contributes one
minus sign per inverse-stable orbit. Its combination with the angular
unit therefore cancels in the \(b\)-dominant case and survives in the
\(a\)-dominant case or when \(v(i)>d\). The sign of the simple residual
factor is still required; the local orbit rule alone is not the sign
of the full discriminant.

## Exact local discriminant thresholds at \(p>n\)

At a reciprocal stationary center with \(d>0\), let \(u=v(P(\tau))\) and
\(v=v(P'(\tau))\). Since \(p>n\), these are the depths of \(a,b\) above.
The differential identity
\[
 m^2P-TP'-(T^2-4)P''=NB
\]
shows \(v_p(P''(\tau))\ge d\) and \(P'''(\tau)\) is a unit:
differentiate and use \(B'(\tau)\ne0\) mod \(p\). Thus \(P\) has a
local degree-three Weierstrass factor. Write \(P(\tau+X)=U(X)Q(X)\)
in the completed local ring, \(Q=X^3+A X^2+C_1X+C_0\) and \(U\) a unit.
Comparing the first three coefficients proves
\[
 v(C_0)=u,\quad v(A)\ge d,\quad
 v(C_1)=v\ \ (v<u),\quad v(C_1)\ge u\ \ (u\le v).
\]
The cubic discriminant is
\(A^2 C_1^2-4C_1^3-4A^3 C_0-27C_0^2+18 A C_1 C_0\).
If \(u\le v\), its depth is \(2u\) with normalized leading word
\(-27\) times a square. If \(v<u\), its depth is
\(\min(2u,3v)\) when unequal, and at least \(2u\) when equal.
At a tie the leading test is exactly
\(-27(C_0/p^u)^2-4(C_1/p^v)^3\bmod p\).
The other terms have strictly larger depths in all these statements.
These are local valuations over the trace field; the rational norm
weights each orbit by **its trace degree**. Unrelated repeated factors
of \(P\bmod p\) must not be counted as part of this cluster.

For \(I\), the same differential equation gives
\(v_p(I'(\tau))\ge d\) and \(I''(\tau)\) a unit, since
\(I''=(m-2)P''-(T+2)P'''\). Its local Weierstrass factor is quadratic
with constant depth \(j=v_p(I(\tau))\ge d\) and linear depth at least \(d\),
by coefficient comparison. Its local discriminant has depth \(j\) when
\(j<2d\) and at least \(2d\) otherwise. In particular the necessary gate
for a nonsquare orbit unit is **equivalent to local \(I\)-discriminant
depth exactly \(d\)**. At depth one, the local \(P\)-discriminant depth
is 3 precisely for slope dominance, and 2 otherwise. These numerical
tests are stronger than counting reciprocal factors modulo \(p\), but
they do not decide the tied angular sign.

The actual \((n,p)=(21,41)\) has an inverse-stable quadratic singular
packet. Modulo \(p^7\) the actual \(a,b\) have depths 1 and 1, with a
nonsquare angular norm. On the same residue packet varying the constant
by \(41t\) for \(0\le t<41\) yields 39 tied, one constant-dominant and
one slope-dominant case. **The tied cases have both signs** (19 square,
20 nonsquare), all with local \(P\)-discriminant depth 2; every shift
has local \(I\)-discriminant depth 1. Thus even the two index depths and
the residual packet together do not determine the angle for arbitrary
lifts. The counterexample is to this auxiliary inference, not a
counterexample to Yamamura.

## A real constraint on the actual cyclotomic packets

Let \(\alpha=e^{2\pi i j/n}\), \(1\le j\le m-1\), and
\(z=(-1)^j e^{\pi i j/n}\). On these torsion points
\[
 F_n(\alpha)=1+\int_0^1 (1-r^n)\frac{\alpha}{1-r\alpha}\,dr.
\]
The imaginary part has the sign of \(\sin(2\pi j/n)\), which is positive
for this choice of \(j\). Comparing the anti-coordinate identity above
therefore gives \(\operatorname{sign}I(\tau)=(-1)^j\). Also
\(\Re(F_n(\alpha)/z)=\Re z[1+\int_0^1(1-r^n)(1-r)/|1-r\alpha|^2\,dr]\),
so \(P(\tau)\) has the same alternating sign. At the endpoints
\(P(-2)=(-1)^m2F_n(-1)\), \(P(2)=2F_n(1)>0\), and \(I(-2)=mP(-2)\);
\(F_n(-1)>0\) by the paired alternating sum. Thus \(P\) has exactly one
simple root between each adjacent pair in \(\{-2\}\cup Z(B)\cup\{2\}\),
and \(I\) has exactly one between each adjacent pair in
\(\{-2\}\cup Z(B)\). This follows by sign changes and the degree bounds.
In particular \(P,B,I\) do not have a common cyclotomic zero in
characteristic zero.

For the slope coordinate the same integral gives
\[
 \operatorname{Im}(F_n(\alpha)/z)
 =\operatorname{Im} z\,\left(-1+
       \int_0^1 (1-r^n)(1+r)/(1+r^2-2r\cos(2\pi j/n))\,dr\right).
\]
The bracket is strictly increasing in the cosine. Thus \(P'\) vanishes
at at most one root of \(B\); by conjugacy, that trace would have to be
rational. The only odd conductor \(>1\) with real degree one is 3, and
there the bracket is negative since \((1+r)/(1+r+r^2)<1\) for \(r>0\).
Consequently \(\gcd(P',B)=1\) over \(\mathbb Q\) as well.

The actual norm values \(|F_n(\alpha)|^2\) on the roots of \(B\) are
strictly increasing in the corresponding cosine. To see this, expand
the norm using the integral. The real linear kernel
\(\Re(\alpha/(1-r\alpha))\) is strictly increasing. For the cross term,
\[
 \Re\frac1{(1-r\alpha)(1-t\bar\alpha)}
 =\frac{\Re(1-r\alpha)^{-1}+\Re(1-t\alpha)^{-1}-1}{1-rt}.
\]
Both real resolvent terms are increasing for \(0\le r,t<1\); the
nonnegative weights and the strictly increasing linear term give the
claim. Endpoint issues do not arise for the nonidentity torsion roots,
and the integral is finite. Thus each critical norm generates its
own real cyclotomic field, and there is no characteristic-zero
coincidence of critical norms even across conductors. This does not
rule out prime-by-prime coincidences or square rational norms.

## Verification and first gap

    python3 Yamamura/Research/check_reciprocal_angular_index.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The Python replay uses exact rational resultants and explicit Hensel
lifting, independent quadratic reduction for the raw harmonic norm,
generic cubic resonance checks, finite-field anti-gate checks and exact
rational Sturm isolation for the interlacings. Lean checks the
anti-coordinate square and invariance, two cubic leading identities,
and the strict real-kernel order lemma. The local-field, analytic
integral and cyclotomic linkages are written mathematics.

First open obligation: prove that the **actual** coordinates and simple
residual sign supply a surviving witness, or exclude required marked
support, at every prescribed Q3 prime square. The anti-coordinate
gate is necessary and the tied counterexample shows why depth alone
does not finish the problem.
