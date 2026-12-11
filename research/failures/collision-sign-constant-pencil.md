# Exact derivative does not exclude simultaneous collision signs

Parent #1 (exploration/target); compare #689, #691, #693, and #694.
This isolates the strength of the unresolved step in #693. The
polynomial in the global construction is **not** the constant-one
input, and is not a counterexample to Yamamura.

## Claim and exact global example

At degree \(25\), infinitely many integer shifts \(A+c\) of the
actual cleared polynomial \(A=L_{25}F_{25}\) have all the following
properties simultaneously:

* Every nonconstant coefficient is unchanged; the exact derivative
  is \(L_{25}G\), \(G=F_{25}'\).
* Both harmonic Hankel forms of #693 have the same, **complete**
  odd collision support \(\{31\}\) (corank at least two).
* The discriminant squareclass is square over \(\mathbf Q_{31}\),
  and the products on the entire collision support are
  \((\epsilon(U),\epsilon(V))=(-1,+1)\). Thus every nonsingular
  restriction of either form passes the corresponding #693 equation.
* The rational discriminant is nevertheless nonsquare: it has an
  odd valuation at \(4572551\), outside the collision support.

Put \(R(T)=\operatorname{Res}(G,A+T)\), a monic polynomial of degree
24 with integer coefficients. Over any finite field in which
\(G\) is squarefree, its roots are the negatives of the values at
the roots of \(G\), counted with multiplicities. Therefore a
collision for some shift is possible only at a prime dividing
\(\Delta=\operatorname{disc}(R)\), except the degree prime, which
we handle directly. The exact computation in the replay gives
\(\Delta\ne0\). There is also a general explanation for any odd
degree: at nonidentity \(n\)-th roots \(z\) the actual harmonic
sum has the integral expression
\[
 F_n(z)=1+\int_0^1(1-t^n)\frac{z}{1-tz}\,dt.
\]
Its real part strictly increases with \(\operatorname{Re}z\), since
the derivative of the real integrand with respect to that variable
is \((1-t^2)/(1-2t\operatorname{Re}z+t^2)^2>0\) for \(0<t<1\).
At the two conjugate roots of the same real part the imaginary
parts are nonzero with opposite signs. Thus no critical values
coincide over characteristic zero.

Unshifted at \(n=25\), the gcd of the coefficients of
\(R(0) A^{-1}\bmod G\) is exactly 31. This is the content of the
adjugate of the multiplication matrix (its first column suffices).
At each tame prime, it is divisible by \(p\) iff the kernel of
multiplication has dimension at least two. Both forms have exactly
this same collision criterion at \(p\nmid n\), since \(1-X\) is
then a unit in \(\mathbf F_p[X]/G\). At \(5\), \(A\) is a unit in
that algebra and \(1-X\) has kernel of dimension one; thus neither
odd collision support gains a prime there.

Define \(T_0=\operatorname{lcm}(|\Delta|_{31\text{-free}},8,5,4572551^2)\).
Take the CRT class of all \(c\) such that
\[
 c\equiv0\pmod{T_0},\qquad
 c\equiv31\cdot4L_{25}\pmod{31^2}.
\]
It is nonempty since \(31\nmid T_0\). This excludes every collision
prime other than 31, **without factoring \(\Delta\)**: at a prime
dividing \(\Delta\) distinct from 31 the original reduction is
unchanged; other tame primes cannot acquire two contacts. It also
preserves the dyadic data (shift divisible by 8) and the original
valuation 1 of \(R(0)\) at \(4572551\). The replay computes one
positive representative (19,171 bits), along with its digest.

At \(31\) the two linear factors are \(X-2,X-4\). Dividing the
lifted evaluations of \(F_{25}+c/L_{25}\) by 31 gives units
\(14,10\), compared with \(10,6\) before shifting. The regular
resultant unit is 1; the full valuation is 2 and divided unit
is \(14\cdot10=16\bmod31\), a square. For the first trace form
the Hasse sign is \(\chi_{31}(-14\cdot10)=-1\).
For the second multiply by
\(\chi_{31}((1-2)(1-4))=-1\), giving \(+1\).
Scaling back by \(L_{25}\) changes neither sign because there
are exactly two odd-depth places and the determinant is locally
square. The entire collision support therefore meets **all**
the simultaneous demands; a separate odd prime detects
nonsquareness.

## The actual harmonic polynomial can realize the local pattern

This does not require shifting even the constant term at an
individual place. At the actual strict-Q3 degree \(n=7307^2\),
the collision at \(p=102299\) from #689 has exactly two
stationary roots \(82597,64415\), each depth one. Their divided
digits are \(93088,33108\). The regular normalized product is
\(11181\); the full unit is \(56322\), a square; the two Hasse
signs are precisely \((-1,+1)\). This is a direct calculation
of the full **two-sign** local pattern, not just \(H_p(1)\).
It says nothing about all other primes at this degree.

In fact infinitely many actual strict-Q3 degrees \(n'=7307^{2t}\)
realize the same pattern at this fixed prime. Write \(q=7307\),
\(n_0=q^2\), and \(b=\lfloor n_0/p\rfloor\). Let \(K(X)=
\sum_{j=1}^b X^{j-1}/j\) over \(\mathbf F_p\), and \(H\) the
degree-two stationary factor. Take
\[
 P=p\,\operatorname{lcm}_{1\le j\le b+2}(p^j-1).
\]
The class of \(X\) has order dividing \(P\) modulo \((X-1)HK\):
the irreducible residue degrees are at most \(b+2\), and the
nilpotent factor is killed by one \(p\)-th power since \(b+2<p\).
Also \(v_q(P)=1\) because \(p-1=14q\), \(b+2<q\), and LTE gives
\(v_q(p^j-1)=1\) throughout. By taking \(t-1\) a multiple of the
order of \(q^2\bmod(P/q)\) we have \(n'\equiv n_0\bmod P\).

In this fixed progression choose arbitrarily late simultaneous
near-returns of \((t-1)(\log_2 n_0,\log_p n_0)\) modulo one, with
the second coordinate small and positive. Such returns exist by
compact torus recurrence, inversion in the closure of the positive
orbit, and irrationality of \(\log_p n_0\), which excludes a
zero second residual at any nonzero return. The first coordinate
preserves the strict Q3 inequalities, and for \(e=\lfloor
\log_p n'\rfloor\) the second ensures
\(\lfloor n'/p^{e-1}\rfloor=n_0\) with \(e\ge2\).

At \(p\), the harmonic leading band remains \(b\). The congruence
modulo \(P\) preserves the stationary gcd and the quotient
\((S_{n'}/H)\bmod K\) by first reducing \(X^{n'}-1\) modulo
\((X-1)HK\). It also preserves the leading-coefficient factor in
the regular resultant (as \(p-1\mid P\)). Thus the regular unit
remains \(11181\). At the two split Teichmüller roots, reduction
of \(p^eF_{n'}\bmod p^2\) retains only terms whose denominators
are divisible by \(p^{e-1}\). Reindexing them gives the nonconstant
sum of \(pF_{n_0}\), and the constant term disappears. The divided
digits become \(93087,33107\), the full square unit becomes
\(80134\), and both Hasse signs remain \((-1,+1)\).
These are actual degrees, though the conclusion controls
one collision prime, not the global collision set.

## Reproduction and next obligation

    python3 Yamamura/Research/check_collision_sign_pencil.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The replay computes the exact characteristic polynomial and
adjugate identity for the shifted degree, local unit digits by
independent terms, and the actual large-degree pair via harmonic
blocks. Lean checks the constant derivative, repeated-factor
derivative, pair-angle algebra and exact residues; the local
Hasse, matrix, CRT and recurrence links are written mathematics.

**Consequence for the desired exclusion:** a proof cannot
deduce a contradiction from the exact derivative and the
two Hasse equations alone (even retaining every nonconstant
harmonic coefficient). It must use further information about
the constant-one value or couple the distinct odd rational
places globally. The actual harmonic example also rules out a
placewise contradiction from the two signs. Neither result
proves nor refutes simultaneous global realization for the
unshifted harmonic polynomial.
