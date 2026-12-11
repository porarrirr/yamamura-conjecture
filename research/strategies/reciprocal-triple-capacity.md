# Reciprocal triple capacity and a trace discriminant identity

Refs #1, #657, #660, #670, #671. Mathematical research; the target and route
are unchanged. This works on the actual constant-one polynomial, not a
generic perturbation. The above-degree capacity itself allows a constant shift.

## Actual trace eliminant

Let \(n=2m-1\ge3,\ N=n+1=2m,\ F=F_n,\ S=F'=1+\cdots+X^{n-1}\).
Write \(R=X^nF(1/X)\) and \(W=F+XR\). Then
\[
 XR'=nR-S,\qquad W'=NR,\qquad nXW'-X^2W''=NXS.
\]
The first identity uses \(X^{n-1}S(1/X)=S(X)\). The remaining two follow by
differentiation. Since \(W\) is monic reciprocal of degree \(2m\), put
\(T=X+X^{-1}\), \(Y=X-X^{-1}\), \(W=X^mP(T)\); \(P\) is monic, degree \(m\).
Similarly put \(B(T)=X^{1-m}S(X)\). It is explicitly \(1+\sum_{j=1}^{m-1}C_j(T)\),
where \(C_0=2,C_1=T,C_j=TC_{j-1}-C_{j-2}\).

Using \(X\partial_X T=Y\) and \(X\partial_X Y=T\) in the third identity gives
\[
 m^2P-TP'-(T^2-4)P''=NB.
\]
Moreover \(F=W-XW'/N\). Consequently
\[
 J=m^2P^2-(T^2-4)(P')^2,\qquad
 J(T)=N^2F(X)F(1/X),\qquad J'=2N\,P'B.
\]
The top degree cancels, giving \(\deg J=n\) and leading coefficient \(N^2/n\)
(equivalently compare the extreme Laurent coefficient of \(F(X)F(1/X)\)).
On the \(P'\) critical packet the values of \(J\) are squares **identically**,
unlike those on \(B\).

For \(J_0=J/N^2\) the exact rational discriminant comparison is
\[
 \operatorname{disc}(J_0)=
 \left(2N^{-m}\operatorname{Res}(P,P')\right)^2\,\operatorname{disc}(F).
\]
Use the convention \(\operatorname{Res}(A,B)=a_A^{\deg B}\prod_{A(\xi)=0}B(\xi)\).
Writing \(U=\operatorname{Res}(P',P)\), evaluation at the roots of \(P'\)
gives \(\operatorname{Res}(P',J)=m^{2m-3}U^2\). The exponent \(2m-3\) includes
the one-degree defect of \(J\). Evaluation at the roots of \(B\), which
correspond to the nonidentity \(n\)-th roots in inverse pairs, gives
\(\operatorname{Res}(B,J)=N^{2(m-1)}\operatorname{Res}(S,F)\).
Multiplying the two factors in the derivative resultant, their reversal
signs cancel. Dividing by \(\operatorname{lc}(J)\) and then scaling to \(J_0\)
gives the claimed identity.

The multiplier is nonzero: \(F\) has all roots strictly outside the closed
unit disk. Indeed \((1-X)F=1-\sum_{j=2}^n X^j/(j(j-1))-X^{n+1}/n\), with
positive subtracted coefficients summing to 1; equality on the unit circle
requires \(X^2=X^3=1\) and \(F(1)>0\). Thus \(F\) and \(R\) are coprime;
\(W\) and \(W'=NR\) are coprime, so \(P\) is squarefree. The map \(x\mapsto
x+x^{-1}\) is injective on the complex roots of \(F\) and equivariant.
It therefore preserves the splitting field and its permutation action, not
just the rational discriminant class. For orientation on reciprocal
trace polynomials see [Meyn–Götz](https://www.mat.univie.ac.at/~slc/opapers/s21meyn.pdf);
the harmonic differential identities above are proved directly.

For any prime \(p>n\), \(N\) is a unit (it is even and \(n\ge3\)) and
\[
 v_p(\operatorname{disc}J_0)=v_p(\operatorname{disc}F)
                   +2v_p(\operatorname{Res}(P,P')).
\]
This separates trace-induced ramification from the actual witness, even at
bad-reduction primes. Do not count a collision introduced by the trace map
as a new witness. At the actual strict-Q3 degree \(n=25\), both \(p=41\)
and \(p=73\) give valuation **zero** for \(\operatorname{disc}F\) and
valuation **two** for \(\operatorname{disc}J_0\); the original normalized unit
is nonsquare in both cases. At \(n=21,p=41\), exact valuations are 2 and 6.

## Triple capacity, including other repeated reciprocal pairs

Work in characteristic \(p>n\), with the actual \(F\) or any constant shift.
Let \(D=\gcd(F,S)\) be monic, and \(A=\gcd(D,D^*)\) monic, so \(A\) is the
complete set of reciprocal critical pairs. A root of \(W\) is repeated
exactly at a common root of \(F,R\). Its multiplicity is exactly three at
a root of \(A\) and exactly two at every other common root. In fact
\(W''=NR'\), \(XR'=nR-S\), and at a root of \(A\) one has
\(W'''=-NS'/X\ne0\). Common roots are nonzero since \(R(0)=1/n\);
the nonidentity torsion roots are simple in \(S\). Thus if
\(E=\gcd(F,R)/A^2\) with monic gcd,
\[
 \gcd(W,W')=A^2E,\quad \gcd(W,W',W'')=A,\qquad
 3\deg A+2\deg E\le n+1.
\]
Here \(E\) is squarefree and coprime to \(A\). This improves the plain
multiplicity-two bound \(2\deg A\le n\) without a split assumption.
If \(p\) has even order modulo \(q\) at \(n=q^2\), inversion belongs to
every singular Frobenius orbit; hence \(A=D\). By #660 a singular upper
orbit must have the same residue degree \(f=\operatorname{ord}_q(p)\) as
the lower ones. Their *combined* orbit count is at most
\(\lfloor(n+1)/(3f)\rfloor\), less if noncritical common roots use degree.
In particular for \(q\equiv23\bmod24,\ f=q-1\), saturation would force
\(P=H^3(T-c)\) with \(H\) the selected trace factor, because the remaining
degree is exactly one. These are restrictions on support, not proof
that any member of the sector is singular.

A pointwise check beyond the degree count: if \(P=H^3L\) at the selected
trace packet, its identity with \(B\) gives
\[
 L \equiv -\frac{m}{3}\frac{B/H}{(T^2-4)(H')^2}\pmod H.
\]
The denominator is a unit mod \(H\): \(H\mid B\), \(B\) is squarefree and has
no roots at the endpoints. This follows by dividing the differential
identity by \(H\) and reducing; the only surviving term on the left is
\(-6(T^2-4)(H')^2L\). Hence in the linear-residual sector every selected
period has to be on this same affine polynomial. No use of an assumed
uniform saturation or of a congruence scan.

If \(p=n+g\), the short reciprocal trace from #657 pulls back to
\(J_g=F_{g-1}+X F_{g-1}^*\). This follows by tail reindexing of the finite
logarithm, using \(X^p=X^g\) on \(n\)-torsion and
\(L_p(X)+X^pL_p(1/X)=0\). In the actual constant-one case \(A\mid J_g\).
If \(U=A\cap Z(F_{g-1})\) and \(V=U\cap Z(X^{g-1}-1)\), expressed as
monic gcds, the multiplicity identities applied to \(F_{g-1}\) prove
\(\deg A+\deg U+\deg V\le g\), a weighted refinement when the complementary
polynomial also vanishes. The third group is necessarily split because
\(X^{g-1}=X^{p-1}\) there.

## Inert angular bookkeeping

If \(\alpha\) is odd torsion in an inverse-stable orbit of length \(2e\),
take the unique odd-order square root \(z\) in its cyclic torsion group.
It satisfies \(z^{p^e}=z^{-1}\). Then
\((1-\alpha)(1-\alpha^{-1})=-(z-z^{-1})^2\). The square is a nonsquare in
\(\mathbb F_{p^e}\): its two roots are opposite nonzero trace-zero
elements of the quadratic extension. Taking norms shows
\(\chi_p(h(1))=-\chi_p(-1)^e\) for this monic orbit polynomial \(h\).
Two distinct reciprocal orbit polynomials of equal degree \(f\) instead
contribute \(\chi_p(-1)^f\), since the product of their values at 1 is, up
to a square, \((-1)^f/N(\alpha)\) and \(N(\alpha)\) is odd torsion.
Thus for any inverse-stable set of degree \(a\) with \(r\) inverse-stable
irreducible factors, \(\chi_p(A(1))=(-1)^r\chi_p(-1)^{a/2}\).

In the inert \(q\equiv7\bmod8,\ (q/p)=-1\) sector of #661 one has
\(p\equiv1\bmod4,\ A=D\), and \(\chi_p(D(1))=(-1)^r\). For \(n=q^2\), the
residue half-degree \(f/2\) is odd. The coefficient content valuation in
the inert quadratic field has parity equal to the sum of stationary
depths, since the norm down to \(\mathbb Q\) doubles valuations there.
With depth one throughout and odd content depth the prefactor in #671
is therefore **negative**. This does not fix the product of the actual
angular digits with the sign of the simple residual factor. An actual
nonsplit control \(n=21,p=41\) has depth sum 2 and nonsquare unit, but
shifting the constant by \(41t\) keeps the same reciprocal packet and depth
sum for every \(t\), while giving both unit signs (20/21); this tests and
rules out a residue-only extension valid for arbitrary lifts. Compare #495
for the corresponding Haar analysis. It is not an actual prime-square
counterexample.

## Reproduction and first gap

    python3 Yamamura/Research/check_reciprocal_triple_capacity.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The checker compares 50 exact rational discriminants and trace pullbacks,
782 actual finite-field rows for odd \(3\le n\le83\) and \(n+2\le p<n+92\),
197 synthetic residue constants and 41 independently evaluated exact integer
resultants in the nonsplit control. Lean checks the coefficient derivative
identity, cubic divisibility, degree budget, and trace-eliminant derivative
and square-valued packet. The resultant comparison and cyclotomic norm
linkages are written mathematics, not Lean declarations.

First gap: control the actual angular digit product, or exclude the
necessary marked inert/cross-conductor support for every prescribed Q3
prime square. The transform isolates a square critical packet exactly,
but offers no uniform sign of the actual \(B\) packet yet.
