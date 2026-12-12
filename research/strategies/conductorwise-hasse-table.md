# Individual conductor Hasse products in strict Q3

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7649857607).
Refs #693, #755, #760, #763. The full harmonic Hasse products
are known; this separates them at *each prescribed conductor*
before summing over the stationary polynomial.

Let \(n\) be a strict-Q3 odd square, \(M=2^{\lfloor\log_2 n\rfloor}\),
and \(d>1\) divide \(n\). In \(K_d=\mathbb Q(\zeta_d)\) put
\(z=\zeta_d\), \(r=\varphi(d)\), and
\(b=MF_n(z)z^{-M}\). Consider the normalized forms
\[
     U_d=T_b,\qquad V_d=T_{(1-z)b},
     \qquad T_c(y)=\operatorname{Tr}_{K_d/\mathbb Q}(c y^2).
\]
The monomial \(z^{-M}\) is a square. The rational scale
\(L_n/M\) needed for the unnormalized forms of #693
is treated below; it cannot be silently omitted.

Write \(s=1\) if \(d\) is squarefree, otherwise 0. Put
\(\delta=0\) if \(d\) is not a prime power; if \(d=q^j\),
define \((-1)^\delta=(2/q)\).
Then, **for every such prescribed conductor,**
\[
 \boxed{\epsilon_2(U_d)=(-1)^{s+\delta},
 \quad
 \epsilon_2(V_d)=(-1)^{\binom{r/2}{2}}.}
\]
Both real signs are \((-1)^{\binom{r/2}{2}}\). Hence
the odd-place Hasse product of \(V_d\) is always **+1**;
the odd-place product of \(U_d\) is
\((-1)^{s+\delta+\binom{r/2}{2}}\).
For a prime-square upper packet \(d=q^2\) the two
normalized odd-place products are both positive. Thus
separating that upper packet alone does not produce a
negative global parity condition of this kind. But for
the primitive packet at \(n=(q r_0)^2\) with distinct
\(q,r_0\equiv3\bmod4\), the normalized odd-place pair
**is \((-1,+1)\)** on the primitive packet itself,
before any lower-conductor products.

## 1. Determinants and characteristic norms

Put \(\eta=1\) when \(3\mid d\) and \(d/3\) is squarefree,
and put \(\eta=0\) otherwise. In Q3 the mod-8 norm table
of #763 has normalized full-root residue 5 for every odd
size except size 3, where the residue is 1. By Möbius
inversion the individual conductor weight norm is therefore
\(N_{K_d/\mathbb Q}(b)\equiv5^\eta\bmod8\); the monomial
does not affect it. Cyclotomic trace discriminants at 2
give
\[
 \operatorname{disc}(\Phi_d)\equiv
 \begin{cases}
   (-1)^{(q-1)/2}q,&d=q^j,\\
   1,&d\text{ has at least two prime divisors}
 \end{cases}\pmod8.
\]
Indeed in the usual discriminant formula the numerator
\(d^r\) is an odd square, the denominator exponent at a
prime is \(r/(q-1)\), and these exponents are even in the
non-prime-power case, as is \(r/2\). The determinant of
\(U_d\) is this discriminant times \(5^\eta\); for \(V_d\)
multiply also by \(\Phi_d(1)\), which is \(q\) for a
prime power and 1 otherwise. Thus in the \((-1,5)\) unit
coordinates the exponents of 5 are \(\eta+\delta\) for
\(U_d\) and just \(\eta\) for \(V_d\), reduced modulo 2.

Both trace lattices at 2 are unimodular and odd: the
cyclotomic extension is unramified, the two weights are
units, and the characteristic linear functional is nonzero
by perfection of the unramified trace pairing. In the
notation \(x=z^{M/4}\), the actual Q3 digit is
\[
  b\equiv1+2(x^{-2}-x^2)+4(x^{-3}+x^{-1}+x)\pmod8.
\]
A characteristic vector for \(U_d\) is 1. Write \(c_d(j)\)
for the Ramanujan trace of \(z^j\). Replacing \(z\) by
\(x\) permutes the primitive roots. Inversion cancels the
two terms with coefficient 2. Thus the characteristic
norm for \(U_d\) is
\[
  C_U\equiv r+4c_d(3) \equiv r+4(s+\eta)\pmod8.
\]

For \(V_d\), write \(z=u^2\) on primitive \(d\)-th roots.
A characteristic vector is \((1-u)^{-1}\); this is
integral at 2 and gives the required inverse square root
of the weight modulo 2. Put
\[
  J_d(t)=\sum_{u\ {\rm primitive}\ d}
           (1+u)u^t/(1-u).
\]
On all *nonidentity* \(D\)-th roots the corresponding sum
is 0 at \(t=0\bmod D\) and \(2(t\bmod D)-D\) otherwise:
inversion gives the initial value, and consecutive differences
are geometric root sums. Möbius inversion expresses \(J_d\)
by these complete sums. The parity of the complete sum is
\(1_{D\nmid t}\) for odd \(D\). The characteristic norm is
\[
 \begin{split}
 C_V&\equiv 2(J_d(-M)-J_d(M))
        +4(J_d(-3M/2)+J_d(-M/2)+J_d(M/2))\pmod8\\
    &\equiv4\eta\pmod8 .
 \end{split}
\]
Here \(J_d(-t)=-J_d(t)\), and the odd divisors of \(M\)
and \(3M/2\) are respectively \(1\), and \(1,3\).
The parity sum is therefore precisely the conductor
contribution \(\eta\), with no assumption on factorization
of any harmonic norm.

## 2. Recover signs and the rational scale

An odd unimodular dyadic form diagonalizes with odd
units \(u_i\) (one odd line absorbs an even plane if
necessary). Write \(u_i=(-1)^{e_i}5^{f_i}\bmod8\) and
\(E=\sum e_i,F=\sum f_i\). Its characteristic norm is
\(\sum u_i\equiv r-2E+4F\bmod8\);
its Hasse sign is \((-1)^{\binom E2}\). This formula
uses neither a square determinant nor a sign assumption:
only \(E\bmod4\) enters. Substituting \(C_U,C_V\) gives
\(E_U=2(s+\delta)\bmod4\) and \(E_V=r/2\bmod4\).
This proves the table. The real signatures are balanced
because each complex place contributes one positive and
one negative direction, and the odd-place products follow
by reciprocity.

For the unnormalized weights multiply by the dyadic unit
\(u=L_n/M\). If \(u\equiv(-1)^{e_u}5^{f_u}\bmod8\), the
scale correction to a rank-\(r\) even form is
\((-1)^{e_u(r/2+e_{\det})}\), using the unit Hilbert
formula. Here \(e_{\det}=0\) for \(U_d\), and
\(e_{\det}\equiv r/2\bmod2\) for \(V_d\). Thus the
unnormalized \(V_d\) also has positive **total odd**
product, while \(U_d\)'s odd product may change by
\((-1)^{e_u r/2}\). The prime-square upper neutrality
above is specifically for the normalized forms.

## Consequence for a prescribed degree and remaining gap

If the normalized odd product for \(U_d\) is negative,
and the product over odd primes through degree is positive,
then there is a prime \(p>n\) with a negative actual
Hasse sign **in this conductor**. At such a prime the
cyclotomic algebra is unramified and a unit harmonic
weight gives a unimodular trace pairing with positive
Hasse sign. Thus there is an actual harmonic contact.
If an independent support argument says every above-degree
contact prime in this conductor has just one orbit of odd
residue degree, its depth must be odd: with even depth
all the diagonal scaling factors would have even valuation,
leaving a unit form and positive sign. That prime would
then give an odd norm valuation in this conductor; ruling out
other odd packet valuations there gives a full witness.

Both the *through-degree product* and this *above-degree
support/cancellation* assertion are required. The table
alone does not prove either, and at a prime-square upper
packet its normalized product is positive, not negative.
The criterion is an unbounded, pointwise reduction
particularly for composite primitive conductors, not a
universal nonsquareness conclusion.

### A direct through-degree screen for the normalized forms

At an odd \(p\le n\) not dividing \(d\), let \(\nu\) be the largest
denominator valuation and \(H_b\) its normalized leading digit.
If \(\gcd(\overline{\Phi_d},H_b)=1\), the integral normalized
trace \(T_{p^\nu F_n}\) is unimodular, with determinant unit
\(\Delta_U=\operatorname{disc}(\Phi_d)\operatorname{Res}(\Phi_d,H_b)\)
modulo \(p\); for \(V\) multiply by \(\Phi_d(1)\).
Removing the odd-prime scale \(p^\nu\) and restoring the
global dyadic scale \(M\) gives the exact local normalized sign
\[
     \epsilon_p(T_b)
       =\chi_p((-1)^{r/2}\Delta_U)^\nu .
\]
The same formula with \(\Delta_V\) gives the other sign.
Indeed the unscaled form has Hasse \(+1\); the rank-even
scalar correction for \(p^{-\nu}\) is
\((p,p)_p^{\nu^2\binom r2}(p,\Delta_U)_p^{\nu(r-1)}\).
Odd-prime unit scalars do not change this formula. Thus
at all such primes the small-prime product is a residue
calculation with no lifts. Only ramified primes and actual
contacts need a separate calculation.

For the primitive packet at \(3249=57^2\), the exact
unramified through-degree screen gives \((+,+)\) for
the two normalized products and leaves only the ramified
primes 3 and 19. At \(6561\) it gives \((-,-)\) and leaves
only 3. Neither calculation supplies the missing ramified
signs; in particular these are partial through-degree
products, not a new isolated witness proof.

## Replay

Run python3 Yamamura/Research/check_conductorwise_hasse_table.py
(Python 3.12, SymPy 1.14). It builds 74 actual mod-8 Gram
matrices and independently solves their characteristic
vectors modulo 2 and determinants modulo 8. Lean checks
the exact reconstruction arithmetic and prime-square parity
table; the trace/lattice and reciprocity arguments are
written.
