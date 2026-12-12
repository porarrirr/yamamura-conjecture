# All even prime powers: quadratic content and the tame inert sector

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7653744553).
The quadratic obstruction of [#807](https://github.com/porarrirr/yamamura-conjecture/pull/807)
extends from prime squares to every strict-Q3 degree \(n=q^{2e}\),
\(q\) odd prime and \(e\ge1\), with an explicit \(q=3\)
normalization. An exact reciprocal certificate excludes inert
content in the first **ten** \(p\)-power bands simultaneously
for every \(q\ge5\) and every exponent. This is an infinite
degree and prime statement on those bands, not a full
prime-power nonsquareness proof.

Let \(K_j=\mathbb Q(\zeta_{q^j})\), \(D=(-1/q)q\),
\(k=\mathbb Q(\sqrt D)\), and \(A=L_nF_n\). Define
\[
 C=\prod_{j=1}^{2e}N_{K_j/k}(A(\zeta_{q^j})),\qquad
 g=\operatorname{content}_{\mathcal O_k}(C).
\]
Then \(W=N_{k/\mathbb Q}(C)\) is the stationary resultant.
If \(q=3\), replace \(C\) by \(C'=C\zeta_3^{-2eM}\) where
\(M=2^{\lfloor\log_2 n\rfloor}\); for \(q\ne3\) take \(C'=C\).
The replacement is by an integral unit of norm 1 and a
square in \(k\), so it preserves \(g\), \(W\), and the
rational-squareclass condition. The same notation \(g\)
applies to either element.

The actual residue at the ramified prime above \(q\) is
nonzero square: \(A\equiv (L_n/q^{2e})X^n\bmod q\) and the
total relative degree \(\sum_j\varphi(q^j)/2=(n-1)/2\) is even.
Here the \(q=3\) correcting root is \(1\) in the residue field.
The dyadic word is
\[
 C'\equiv
 \begin{cases}
 1+4[(-3/q)=-1],& q\equiv1\bmod4,\\
 -1+4[(-6/q)=-1],&q>3,\quad q\equiv3\bmod4,\\
 3,&q=3
 \end{cases}
 \quad\bmod8\mathcal O_k. \tag{1}
\]
In particular \(C'\equiv (-1/q)\bmod4\) always, so by
the squareclass argument of #807, if \(W\) is square
\[
       (q/g)=(-1/q),\qquad g\equiv1\bmod4\quad(q\equiv1\bmod4).
\]
When 2 splits, the stronger condition \((2/g)=(-3/q)\)
also holds. All of these use the actual harmonic band,
not only the formal decomposition into norm factors.

## Why the dyadic word survives the tower

Divide \(A\) by its odd dyadic scale \(\lambda=L_n/M\)
and its leading monomial. In a factor of order \(d=q^j\)
put \(z=\zeta_d^{M/4}\). The normalized weight modulo 8 is
\(1+2s+4t\), with \(s=z^{-2}-z^2\) and
\(t=z^{-3}+z^{-1}+z\). The odd scalar in the total
product has even exponent. For \(q>3\) the sum of square
exponents is zero modulo each \(q^j\), so the monomial
cancels in each factor. For \(q=3\), the sum in the half
\(\{a:a\equiv1\bmod3\}\) is \(3^{j-1}\bmod3^j\);
the monomial norm is exactly \(\zeta_3^M\) in each
packet, which accounts for the correction to \(C'\).

When \(q>3\), each upper (\(j\ge2\)) half-period vanishes,
including after multipliers \(2,3,4\): each full set of
lifts modulo \(q^j\) of an exponent modulo \(q^{j-1}\)
sums to zero. Thus for real \(k\) reciprocal pairing gives
upper normalized factor \(1\bmod8\). For imaginary \(k\) the
upper sum of \(s\) is zero, \(\sum s^2=-2m_j\)
(\(m_j=\varphi(q^j)/2\) odd), and \(\sum t=0\). The
upper normalized factor is \(1+4m_j=5\bmod8\).
There are \(2e-1\) upper factors, an odd count, so they
give the same factor \(5\) as at \(e=1\).
The lower calculation of #807 is unchanged.

For \(q=3\) write \(z_1=\zeta_3^{M/4}\),
\(z_1^{-1}=w_1\), so \(1+z_1+w_1=0\).
At \(j=1\) the singleton weight gives \(3+4z_1\bmod8\).
At \(j=2\) the term \(z^{-3}\) contributes \(3w_1\)
in the sum of \(t\), while \(\sum s=0\) and the second
elementary coefficient of the \(s\)'s is \(m_j\) as
before. The normalized factor is \(1+4(1+w_1)\).
Their product is \(3\bmod8\), the identity checked in
Lean. At every \(j\ge3\) all half-periods used vanish,
including after multiplier 3, so the factor is again
\(5\bmod8\), appearing \(2e-2\) times. This proves (1).

## Inert contact bound independent of \(q\) and \(e\)

Take an odd prime \(p\ne q\) with \(p\le n\), write
\(P=p^{\lfloor\log_p n\rfloor}\), \(b=\lfloor n/P\rfloor<p\).
Every geometric contact gives a nonzero root of the
reduction of
\[
                         H_b(X)=\sum_{j=1}^b X^{j-1}/j
\]
of \(q\)-power order; raising the root to \(P\) does not
change its order. If \(p\) is inert in \(k\), Frobenius
in the cyclic group of each packet has even order and
contains inversion. In particular a contact has an
even-degree minimal polynomial \(f\) over \(\mathbb F_p\),
and a root \(r\) satisfies \(r^{p^{\deg(f)/2}+1}=1\).
It has a distinct reciprocal root in \(H_b\) because
its order is an odd power of \(q\), not one.

Use \(L_b=\operatorname{lcm}(1,\ldots,b)\),
\(P_b=L_bH_b\), \(m=b-1\), leading coefficient \(\ell\),
and reciprocal polynomial \(P_b^*(X)=X^mP_b(1/X)\).
If \(r_i\) are the complex roots of \(P_b\),
\[
 \operatorname{Res}(P_b,P_b^*)=
    (-1)^m P_b(1)P_b(-1)\,S_b^2,\qquad
 S_b=\ell^{m-1}\prod_{i<j}(1-r_i r_j).
\]
This follows by separating the diagonal terms of
\(\ell^{2m}\prod_{i,j}(1-r_i r_j)\).
The symmetric polynomial for \(S_b\) gives its value
over \(\mathbb Q\); at primes \(p>b\) its denominator
is a unit. In fact these primes allow specialization
via the monic companion and its exterior square:
\(\det(1-\wedge^2\mathrm{Companion})\) is the unscaled pair
product. If an actual pair of distinct reciprocal roots
exists, then \(p\) divides the numerator of \(S_b\),
even if \(P_b(\pm1)\) also vanish. This avoids false
candidates from roots fixed by reversal.

There is a uniform nonzero bound. All roots \(r_i\) have
\(1<|r_i|\le2\): multiplying \(H_b\) by \(1-X\) uses
strictly decreasing positive coefficients and the
triangle inequality to exclude \(|X|\le1\) (equality
forces \(X=1\), not a root). Applying the support-radius
argument to the reciprocal of \(H_b(2X)\), whose coefficients
are nondecreasing, gives the upper bound. Therefore
the full reciprocal resultant is nonzero and has
absolute value at most \(\ell^{2m}5^{m^2}\).
The elementary bound \(L_b\le4^{2b}\) follows by doubling
(\(L_{2r}/L_r\mid\binom{2r}{r}\)) and rounding to the
next power of two. Hence \(\log|\operatorname{Res}|\le O(b^2)\)
with an explicit constant, so \(p>\ell^{2m}5^{m^2}\)
cannot contribute in the inert sector, for any exponent.
This complements the small-band exact exclusion.

For \(b\le10\) the accompanying checker evaluates the full
integer resultant, verifies the exact square-pair factors,
and for each prime \(p>b\) on that list checks each
even-degree irreducible factor of the reciprocal gcd
against prime powers dividing \(p^{\deg(f)/2}+1\).
For \(q\ge5\), the only surviving even reciprocal contact
pattern is \((b,p,q,\deg f)=(6,19,5,2)\). But \(19\)
**splits** in \(\mathbb Q(\sqrt5)\), so no inert
content occurrence is possible in bands 1–10. This
exception is realized at the actual strict-Q3 degree
\(5^{142}\): \(p=19\) has just the reciprocal pair
\(X^2+15X+1\), of order 5. Since inversion fixes the
quadratic half for \(q=5\), both contacts are on the
same side and \(19\) still does not divide \(g\) there.
Neither this exclusion nor the general resultant bound
controls split collisions involving opposite halves,
or the inert sector for arbitrary unbounded \(b\).

Replay `python3 Yamamura/Research/check_prime_power_quadratic_content.py`.
It checks the exact reciprocal-band certificate and
independent modular relative norms in six actual degrees,
including \(3^8\) and \(13^4\). Lean checks the dyadic
identity and the even count; field and resultant
arguments are written above. Target unchanged.
