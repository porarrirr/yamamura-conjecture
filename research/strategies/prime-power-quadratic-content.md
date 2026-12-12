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

## The \(q=3\) boundary and two actual cancellation families

A single prime in the bad-content sector is possible on the
fixed harmonic input, even with a locally square determinant.
At \(n=3^{90}\), \(p=163\) (band 8), there are just two
depth-one split contacts, with order-\(3\) projections
\(104,58\bmod163\), mutually inverse. Both embeddings of
the Eisenstein quadratic field are met, so \(v_{163}(g)=1\).
Here \((3/163)=-1\), the full angular unit is \(58\) (square)
and the ordered Hasse pair is \((+,-)\).
At \(n=3^{114}\) and the same \(p\) (band 19), the two
depth-one contacts project to \(104,104\), so \(v_{163}(g)=0\).
The full angular unit is \(22\) (square) and the ordered Hasse
pair is \((-,+)\). These are local conditions only.
At the actual \(3^{56},p=17\), band 7 has a single irreducible
quadratic of order 9 and depth one; \(v_{17}(g)=1\), and
the full angular unit \(7\bmod17\) is nonsquare. Thus the
ten-band inert exclusion really needs the restriction \(q\ge5\).

For the two split examples the same local behavior occurs
at infinitely many strict-Q3 exponents of 3. Here is the
recurrence without any assumption of independence of
logarithms. Fix \(E_0=90\) or \(114\), \(p=163\), and the
exact initial first two base-\(p\) digits of \(3^{E_0}\).
For a monic leading band polynomial of degree \(b\)
and its two-root contact factor, the regular unit
can be read from \(X^{3^E}\) modulo their product times
\(X-1\). The nonzero roots of this modulus have orders
dividing \(\operatorname{lcm}_{d\le b+2}(p^d-1)\),
and all multiplicities are \(<p\). Thus it suffices to
preserve \(3^E\bmod L\) where \(L=p\operatorname{lcm}_{d\le b+2}(p^d-1)\).
The \(3\)-part of \(L\) is less than \(3^{E_0}\): indeed
each \(v_3(p^d-1)=v_3(p-1)+v_3(d)\le6\).
Preserve the prime-to-3 part by taking \(E-E_0\) a
multiple of its multiplicative order for 3 and taking
that increment even. This keeps the contacts and regular unit.

For the lifted split roots Teichmüller powers of \(p\)
act as the identity, and after stripping the maximal
power of \(p\) the value modulo \(p^2\) depends just on
the first two base-\(p\) digits (the normalized constant
is zero). Along the indicated progression, simultaneous
returns of \(E\log_p3\) and \(E\log_2 3\) modulo 1 near
their starting values occur for arbitrarily large \(E\),
by compactness of the two-dimensional torus. For example,
subtract two terms in the same cell of an arbitrarily
fine finite partition, choosing increasingly separated
terms, or use exact period if the orbit is finite.
A sufficiently small return preserves the two leading
digits and strict Q3 because \(E_0\) is strictly inside
both relevant intervals and \(p\nmid3^{E_0}\).
This propagates the opposite-side and same-side examples
separately. Therefore neither the existence of a local
square nor the ordered local signs allow either side of
the content test to be suppressed. An argument about
the **combined** sites is still necessary.

The additional Python controls lift each split/non-split
contact modulo \(p^2\), compute the exact complementary
resultant, and check the unit, quadratic side and two signs.
No new Lean claims are used by this follow-up.

## Uniform growing top-layer inert cutoff

Write the degree as \(n=q^E\) and fix a top distance \(J\ge0\)
with \(E>2J\). Suppose \(p\le n\) is inert in \(k\) and a
contact of order \(d=q^j\), \(j\ge E-J\), has residue degree
\(f=2r\) satisfying \(r\le\nu=\lfloor\log_p n\rfloor\).
Then \(p^r+1\equiv0\bmod q^j\), so \(p^\nu\ge q^j-1\)
and the leading band is at most \(q^{E-j}\le q^J\):
\(n/(q^j-1)<q^{E-j}+1\) since \(2j>E\).
The bound on bands also has the elementary Lean inequality
`band_from_conductor`. The reciprocal resultant bound above
now gives
\[
                    p\le B=2^{11(q^J)^2}.
\]
Indeed \(m<b\), \(L_b\le4^{2b}\), and
\(2m\log_2 L_b+m^2\log_2 5<11b^2\).

On the other hand, let \(2r_0=\operatorname{ord}_q(p)\).
The kernel of \((\mathbb Z/q^j)^\times\to
(\mathbb Z/q)^\times\) is a \(q\)-group, so
\(r=r_0q^s\). Since \(p^{r_0}\equiv-1\bmod q\)
and \(q\) is odd, lifting the exponent gives
\(v_q(p^r+1)=v_q(p^{r_0}+1)+s\). Consequently
\[
 q^{E-J}\le q^j
 \le (p^{r_0}+1)q^s
 \le (B^{(q-1)/2}+1)\, E\lceil\log_2 q\rceil .
 \tag{2}
\]
This is a numerical obstruction independent of \(p\).
For every fixed \(q,J\), (2) fails for all sufficiently
large \(E\). More generally it fails on
\(J\le \tfrac12\log_q E-O_q(1)\) once \(E\) is large,
because the logarithm of \(B\) has size \(O(q^{2J})\).
Thus **all** inert contacts with \(f/2\le\nu\) in
a growing top range of conductors are excluded, rather
than just the quadratic residue degree or a fixed
list of primes. This complements the \(p\equiv1\bmod q\)
cutoff of [#598](https://github.com/porarrirr/yamamura-conjecture/pull/598),
without addressing the remaining \(f/2>\nu\) sector or
split-prime opposite-half contributions.

**Both local tests can pass at the very same actual site.**
At \(n=3^{1102}\), \(p=163\), the exact band is 31, the
two contacts are \(X^2+104X+81\), and their order-\(3\)
projections are \(104,58\), on opposite sides. Both depths
are one; \(v_{163}(g)=1\) and \((3/163)=-1\). The complementary
unit is \(47\), the full angular unit \(77\) is square,
and the ordered Hasse pair is the required \((-,+)\).
This fulfills the square, both sign, and bad-content
patterns **at that site**, on an unshifted actual input.
It does not assert that conditions at all other sites
agree. Indeed \(p=29\) gives an independent nonsquare:
band 6 has no contact and the normalized full angular
unit is \(2\), a nonresidue.

The same argument for torus returns applies with \(E_0=1102\).
At \(163\) allow \(b+2=33\) in the period bound, giving
\(v_3(L)\le7\). Multiply the finite congruence modulus
by \(29\operatorname{lcm}_{d\le7}(29^d-1)\); its
\(3\)-part is also bounded far below \(E_0\).
Add \(\log_{29}3\) to the two torus coordinates, which
preserves the first band at the independent prime.
The paired false local signal and the independent true
rational witness therefore persist together at infinitely
many actual strict-Q3 powers of 3. This rules out a proof
that uses just the existence of a locally square site
with both ordered signs and its required content bit
to infer the all-site incompatibility without checking
the other places.

## Unconditional below-degree inert exclusion in the top three cube layers

For \(q=3\) and \(E\ge8\), no inert \(p\le3^E\) gives
**any contact** in the layers \(j=E,E-1,E-2\).
This does not require \(f/2\le\nu\).
Here is the extra residue-orbit argument.

In general if \(r_0=\operatorname{ord}_q(p)/2\le\nu\),
the same lifting-the-exponent identity and the even
cofactor of \(q^{v_q(p^{r_0}+1)}\) in \(p^{r_0}+1\) give
\[
 4r_0q^j\le (p^{r_0}+1)(b-1)
       \le (p^\nu+1)(b-1)<p^\nu b\le n.
\]
For the first bound use \(2r_0q^s=f\le b-1\);
the strict bound uses \(b<p\le p^\nu\).
For \(q=3\) an inert \(p\) has \(r_0=1\), so both
highest layers are impossible. In the third layer
\(n=9d\), \(d=3^{E-2}\); the first inequality forces
\(4p^\nu\le9(p+1)\). Because \(p\ge5\), this
forces \(\nu=1\).

Suppose \(x\) is a contact in this third layer, with
residue degree \(2r=2\cdot3^s\), and put \(y=x^r\).
Then \(y\) has exact order \(d/r\) and lies in
\(\mathbb F_{p^2}\setminus\mathbb F_p\).
The extension \(\mathbb F_p(x)/\mathbb F_p(y)\) has
degree \(r\). Group the coefficients of \(H_b\) by
their exponent modulo \(r\). Each of the \(r\) rows,
\[
            \sum_{k:\ a+kr\le b} \frac{Y^k}{a+kr},
            \qquad a=1,\ldots,r,
\]
must vanish at \(Y=y\). They are all nonempty because
\(b-1\ge2r\). A nonzero constant or linear row cannot
vanish at the quadratic \(y\), so \(b\ge3r\).
Now \(k'=(p+1)r/d\) is a positive even integer:
\(d/r\mid p+1\) and is odd. Also
\[
            k'\le (p+1)b/(3d)\le3(1+1/p)<4.
\]
Thus \(k'=2\), so \(p+1=2d/r\) and \(b<6r\).

If \(r\ge27\), one of the at most two row lengths occurs
at least 14 times, whereas each length is at most 6.
Choose as many rows of that length as columns.
Their Cauchy matrix is invertible over \(\mathbb F_p\):
the row offsets \(a\) are distinct, the column offsets
\(kr\) are distinct, and all denominators \(a+kr\)
are nonzero and at most \(b<p\). This contradicts
the common vanishing (the first monomial is \(1\)).
Hence \(r=1,3,9\). For \(E\ge8\) the bound
\(p\ge2\cdot3^4-1=161\) gives exact
\(b=(9r-1)/2\). For \(r=9\) the five length-four rows
again give a Cauchy contradiction. For \(r=1\) the
distinct reciprocal factor for band 4 has only primes
\(3,5,7\), but \(p\ge161\).
For \(r=3\), \(b=13\), the rows \(a=2,3\) have the
two cubics of #598 with the integer Bézout constant
\(340816=2^4\,7\,17\,179\) (identity Lean-checked here).
But \(p=2\cdot3^{E-3}-1\ge485\). This completes the
inert exclusion. Combining with the \(p\equiv1\bmod3\)
analysis in #598, the only below-degree odd support
left in the three top conductor layers is their
third-layer split candidate \(p=1+2\cdot3^{E-2}\).
Other conductors and above-degree primes can still
cancel it; no statement here proves the full degree
\(3^E\) nonsquare.

## Growing below-degree inert cutoff for cubes, without the residue-degree restriction

For \(q=3\), the row argument also removes the restriction
\(f/2\le\nu\) from the growing top cutoff. An explicit
sufficient condition for no inert contact at any
\(j\ge E-J\) is \(E\ge 2J+48(3^J)^2+3\).
To see this, write \(M=3^J\). The inequalities above
give \(4p^\nu\le M(p+1)\). If \(\nu\ge2\), then
\(p\le 3M/10\) (use \(p+1\le6p/5\)), and
\(n<p^{\nu+1}\le Mp(p+1)/4<M^3\), a contradiction.
Hence \(\nu=1\).

With \(d=3^j\), \(r=3^s\) and \(d/r\mid p+1\), put
\(k'=(p+1)r/d\), even and at least 2. Then
\(b\le \frac{M}{2}(1+1/p)r\le (3M/5)r\).
The row lengths are at most \(L=\lceil3M/5\rceil\).
Cauchy invertibility as above forces \(r<2L\le4M\)
(otherwise at least \(L\) rows share a length).
In particular \(p+1\ge2d/r>3^{E-2J}/2\).
For \(r=1\) use the earlier reciprocal resultant bound
with \(b\le M\). For \(r\ge3\), keep the three rows with
indices \((r/3),2(r/3),r\) and multiply by \(r/3\).
These are precisely the step-3 harmonic rows with cutoff
\(b'=\lfloor3b/r\rfloor\), where \(9\le b'\le 2M\);
the lower bound follows from the quadratic obstruction
to rows of length one or two (\(b\ge3r\)).
The three rational rows have no common root: use the
two-prime Newton polygon argument and the \(b'=10\)
Bézout control of #598, section 1 (the \(b'=9\) case
is also covered there).

Clearing denominators by \(L_{b'}\le2^{4b'}\), choose
a combination \(G=F_2+cF_3\) with \(0\le c\le\deg F_1\)
avoiding the complex roots of the first row. There is
at most one forbidden \(c\) per root. The nonzero
integer \(\operatorname{Res}(F_1,G)\) is divisible by
\(p\); the row \(\ell_1\)-norms are bounded by \(2^{5b'}\)
and \(2^{6b'+1}\), respectively, so the Sylvester bound
is \(2^{12b'^2}\le 2^{48M^2}\).
The lower bound on \(p\) contradicts this under the
displayed sufficient condition. Thus both inert and
nonsplit \(p\equiv1\bmod3\) sectors can be removed below
degree through a growing range of top conductors,
leaving genuinely split primes and the lower layers.
This still cannot guarantee an isolated odd witness.

**Exact \(q=3\) content control.** At the known strict-Q3
degree \(3^8=6561\), the checker multiplies all exact
integer relative norms directly in the Eisenstein
basis and obtains coefficient bit lengths 31,009,629
and 31,009,630 with gcd 1. The normalized \(C'\) then
violates the required \((3/g)=-1\), giving an alternate
nonsquare proof for this actual exceptional-prime case.
Cyclotomic reduction is explicit: fold exponents
modulo \(3^j\), then subtract the last coefficient
block from each of the first two. No factorization
or finite prime cutoff is used for the content.
