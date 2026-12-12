# Proper-order angular probes force an odd relative norm valuation

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7650000841).
Refs #766 (including its parallel all-exponent follow-up), #705, #754,
#755 and #768. The new obligation here is the ramified noncontact
screen and its relative norm consequence. The ramified proof is only
for leading-unit weights; #705/#754 remain necessary at deeper contacts.

Let \(n\) be strict Q3, \(d>1\) an odd conductor dividing \(n\),
\(K=\mathbb Q(z)\) for a primitive \(d\)-th root \(z\),
\(M=2^{\lfloor\log_2 n\rfloor}\), and \(B=MF_n(z)z^{-M}\).
Use \(U=T_B\), \(V_a=T_{(1-z^a)B}\) for \(d\nmid a\), where \(T_c\)
is the trace form with weight \(c\). Published irreducibility and
\(\varphi(d)<n\) exclude a zero weight in characteristic zero.

For odd \(p\le n\), put \(m_p=d/p^{v_p(d)}\),
\(\nu_p=\lfloor\log_p n\rfloor\), \(b_p=\lfloor n/p^{\nu_p}\rfloor\),
and \(R_p=\operatorname{Res}(\overline{\Phi_{m_p}},H_{b_p})\),
where \(H_b(X)=\sum_{j=1}^b X^j/j\) over \(\mathbb F_p\).

**Pointwise consequence.** Suppose \(d\) has at least two prime
divisors, \(R_p\ne0\) for every odd \(p\le n\), and \((R_{p_0}/p_0)=-1\)
for some \(p_0\mid d\). Let \(E\) be the real subfield of the maximal
2-power subextension of \(K/\mathbb Q\). Then \(N_{K/E}(B)\) has odd
valuation at some prime of \(E\) above a rational prime \(\ell>n\).
In particular there is an odd-depth orbit of conductor \(d\) whose
inverse orbit has different depth parity. This does **not** assert
that the rational norm or full discriminant is nonsquare.

## 1. Dyadic table for every angular exponent

The normalized Q3 stationary digit with \(x=z^{M/4}\) is
\[
 B\equiv1+2(x^{-2}-x^2)+4(x^{-3}+x^{-1}+x)\pmod8 .
\]
Use \(z=u^2\) with \(u\) of odd order; a characteristic vector for
\(V_a\) is \((1-u^a)^{-1}\), integral at 2. Write
\[
 J_{d,a}(t)=\sum_{u\ \mathrm{primitive}\ d}
       \frac{1+u^a}{1-u^a}u^t .
\]
It is integral at 2 and \(J_{d,a}(-t)=-J_{d,a}(t)\).
In each complete-root sum at \(D\mid d\), exclude the roots with
\(u^a=1\). With \(g=(a,D)\), grouping by \(a\)-th powers gives zero
unless \(g\mid t\); otherwise it gives \(g\) times the complete
nonidentity \(D/g\)-root sum at exponent
\((t/g)(a/g)^{-1}\) modulo \(D/g\).
As in #766 this sum is 0 at exponent zero and
\(2(t'\bmod(D/g))-D/g\) otherwise. Thus its parity contribution
is \(1_{g\mid t,D\nmid t}\).

In the Möbius sum for \(1_{g\mid t}\), the possible prime exponents
at \(q\mid d\) are \(v_q(d)-1,v_q(d)\). An odd total count requires
exactly one choice at every prime, and only the lower exponent
could be allowed. Hence \(v_q(t)=v_q(d)-1\) and
\(v_q(a)\ge v_q(d)\) for every \(q\), contrary to \(d\nmid a\).
The count is even. The remaining term is the sum over \(D\mid t\),
so \(J_{d,a}(t)\equiv c_d(t)\pmod2\), the Ramanujan sum parity.
The characteristic norm is therefore
\[
 C(V_a)\equiv4(J_{d,a}(M)+J_{d,a}(3M/2))
          \equiv4[3\mid d,\ d/3\text{ squarefree}]\pmod8.
\]
The determinant twist is
\(\Phi_{d'}(1)^{\varphi(d)/\varphi(d')}\), \(d'=d/(a,d)>1\).
This is square if \(d\) is composite with at least two prime divisors
(the degree ratio is even whenever \(d'\) is a prime power); for
prime powers it has the squareclass of \(\Phi_d(1)\).
The full dyadic data of \(V_a\) agree with \(V_1\).
The real signature is unchanged. Thus every \(V_a\) has total odd
Hasse product \(+1\).

## 2. Ramified noncontact signs

Let \(p\mid d\) be odd, \(d=mp^k\), and \(R_p\ne0\).
The local factors are \(F(\zeta_{p^k})\), with \(F/\mathbb Q_p\)
unramified of degree \(f=\operatorname{ord}_m(p)\), or \(f=1\) for
\(m=1\). At a tame root \(y\), the residue of \(p^\nu B\) is
\(M y^{-M} H_{b_p}(y^{p^\nu})\). Frobenius does not change a residue
character or the resultant. Because the residue is nonzero, the
weight is square-equivalent to an unramified lift \(c\) of it, after
restoring the rational scale \(p^{-\nu}\). If \(m\nmid a\), the
additional factor similarly lifts the unit residue \(1-y^a\).

In the basis \(\zeta_{p^k}^i\zeta_p^j\),
\(0\le i<p^{k-1},0\le j<p-1\), relative trace to \(F(\zeta_p)\)
pairs \(i\) with \(p^{k-1}-i\), plus \(i=0\) alone.
The paired blocks are hyperbolic with even half-rank after transfer,
unit square determinant, and sign \(+1\). The remaining tame block
is scaled by \(p^{k-1-\nu}c\). Its unscaled unit Jordan blocks have
ranks \(1,p-2\) and determinant unit squareclasses
\(-1,(-1)^{(p-1)/2+1}\). The mod-\(p\) trace matrix on
\(\zeta_p,\ldots,\zeta_p^{p-1}\) is minus the all-ones matrix, and the
cyclotomic trace determinant has valuation \(p-2\) and unit
\((-1)^{(p-1)/2}\). This gives the ranks and the unit classes.

For \(m>1\), both total parity-block ranks are even, with
odd-valuation block rank congruent to \(\varphi(m)\) modulo four.
An odd-valuation block of even rank \(h\) and unit determinant
part \(A\) contributes \(\chi_p((-1)^{h/2}A)\).
Unramified transfer of each odd-rank unit block contributes
\((-1)^{f-1}\) times its residue character: the discriminant of
the finite-field trace sees the Frobenius \(f\)-cycle.
There are \(g=\varphi(m)/f\) blocks. The fixed tame determinant
units and \(M\) have trivial total character, since \(\varphi(m)\)
is even; the odd-order monomial also has trivial character.
Thus the \(U\) sign is
\[
 (-1)^g\chi_p((-1)^{\varphi(m)/2}R_p)
       =\chi_p(\Phi_m(1)R_p).
\]
The equality is the finite-field trace discriminant of \(\Phi_m\),
whose rational squareclass is \((-1)^{\varphi(m)/2}\Phi_m(1)\).
For \(V_a\) with \(m\nmid a\), the additional tame norm has the
same squareclass as \(\Phi_m(1)\), giving sign \(\chi_p(R_p)\).

For \(m\mid a\) the twist is purely wild. With
\(j=v_p(a)<k\), descend by the same paired trace argument to
\(F(\zeta_{p^{k-j}})\), where the twist is a conjugate of
\(1-\zeta\). Put \(k'=k-j\), \(l=p^{k'-1}\), \(e=l(p-1)\).
Scaling the pairing by \(p^{-(k'-1)}\) leaves Jordan ranks
\(l-1,e-l+1\), at levels zero and one: the original weighted
dual lattice exponent is \(-(ek'-l+1)\) by the cyclotomic
different, and the rescaled exponent is \(-(e-l+1)\).
The level-zero unit determinant is \((-1)^{(l-1)/2}\).
Indeed the first \(l-1\) power-basis coordinates have reduced
entries \(-1_{i+j\equiv0}+1_{i+j+1\equiv0}\) with subscripts
modulo \(l\), by the Ramanujan trace formula. Row zero isolates
\(-1\), followed by an anti-triangular block with \(+1\) on the
anti-diagonal. At \(l=1\) the minor is empty. The full scaled
unit determinant is \((-1)^{e/2}\), as \(N(1-\zeta)=p\).
Both ranks are even and each determinant unit squareclass is
\((-1)^{\mathrm{rank}/2}\). This relation survives a scalar unit
twist and unramified transfer: even rank kills the unit twist and
the finite-field trace discriminant factor. It persists for either
parity after a rational \(p\)-power scaling. The Hilbert formula
therefore gives \(+1\), also after adding the other components
whose determinants have even valuation.

Summarizing at ramified noncontacts:
\[
 \epsilon_p(V_a)=
   \begin{cases}+1&m_p\mid a,\\ (R_p/p)&m_p\nmid a.\end{cases}
\]
At \(m_p=1\) all \(V_a\) have sign \(+1\); the two odd Jordan ranks
of the untwisted calculation give
\(\epsilon_p(U)=\chi_p(MR_p)(-1/p)^{k-\nu}\).

## 3. Relative norm descent, no singleton hypothesis

At odd unramified \(p\), including actual contacts, the ratio of
the \(V_a,V_b\) signs is
\[
 \prod_{\mathfrak P\mid p}
  \chi_{k_{\mathfrak P}}\left(\frac{1-z^a}{1-z^b}\right)
                     ^{v_{\mathfrak P}(B)} .
\]
Each unramified trace block has a single parity of diagonal
valuation. The unit twist changes its determinant character by
the finite-field norm of the ratio. The total determinant change
has square character; consequently the odd Hilbert formula leaves
exactly the blocks of odd valuation. At a noncontact all block
valuations are the same, so the recorded quotient is \(+1\).

Under the through-degree hypotheses, reciprocity therefore gives
\[
 \prod_{\ell>n}\frac{\epsilon_\ell(V_a)}{\epsilon_\ell(V_b)}
   =\prod_{\substack{p\mid d:\\[m_p\mid a]\ne[m_p\mid b]}}(R_p/p).
\]
Choose \(a=m_{p_0}\), \(b=1\); for all other \(p\mid d\), \(m_p\)
contains the full \(p_0\)-part, so the product is negative.
Multiplying either exponent by any unit modulo \(d\) preserves
these divisibility indicators.

Use the real weight \(W=(u^{-a}-u^a)/(u^{-b}-u^b)\), \(u^2=z\).
It differs from the angular ratio by a square (an odd-order
monomial), and every rational Galois conjugate has the same
negative above-degree product. Take \(w=N_{K^+/E}(W)\).
This norm is over the odd-order subgroup, so the sign remains
negative. At an \(E\)-place \(\mathfrak q\) above \(\ell>n\)
the residue character of \(w\) in \(K\) is its character in \(E\)
raised to the relative residue degree. Hence the contracted
exponent is precisely \(v_{\mathfrak q}(N_{K/E}(B))\), and some
such exponent is odd. In particular it cannot come from an
inversion-stable orbit (even residue degree over the real place),
or inverse orbits with identical valuation parity.

Rational descent is still missing. For two prime divisors both
\(3\bmod4\) the real 2-primary field is quadratic: odd norm
valuation can remain at both split places and add to even, or
occur at an inert place and receive the factor two. Overlap with
separate cyclotomic packets is also not excluded. At a prime-power
conductor the single ramified angular mark cannot be varied,
since \(m_p=1\).

## 4. Exact through-degree replays

| \(n=d\) | \(p_0\) | \(R_{p_0}\) | Above-degree \((U,V_1,V_{m_{p_0}})\) | \([E:\mathbb Q]\) |
|---:|---:|---:|:---:|---:|
| 3249 | 19 | 3 | \((-,-,+)\) | 2 |
| 13225 | 5 | 3 | \((-,-,+)\) | 4 |
| 25281 | 53 | 3 | \((+,+,-)\) | 4 |

At \(25281=159^2\), the unweighted pair is neutral above the
degree, but \(a=9\) forces an odd place of the relative norm.
This checked every odd prime through the degree, without
factoring the full harmonic norm or assuming a singleton.
At 3249 the result is complementary to #755/#768, which supply
rational odd valuations there using different arguments.

Replay: **python3 Yamamura/Research/check_angular_trace_probes.py**
(Python 3.12.16, python-flint 0.9.0, SymPy 1.14.0).
The checker constructs 116 mod-8 Gram matrices and 184
ramified Gram matrices directly, using symmetric least-valuation
elimination rather than the trace-block formula. It also checks
all three through-degree screens. Lean checks the sine ratio,
odd character projection, contraction to an odd valuation and
marked arithmetic, not the number-field and Hasse bridges.

First unresolved goal: eliminate \(E/\mathbb Q\) cancellation
at the actual above-degree support. Next replay: run the checker
with **--cases-only**, then test actual orbit projections without
assuming a singleton.

## 5. Two-prime projections and the exact inert-only sector

There is no need to keep the entire maximal real 2-primary
subfield when \(d\) has many primes. For a marked \(p_0\) and any
other prime \(t\mid d\), put \(d'=p_0^{v_{p_0}(d)}t^{v_t(d)}\).
Take \(a=m_{p_0}\) and \(b=d/d'\), so the twist orders are the
pure \(p_0\)-power and \(d'\), respectively. The same above-degree
sign is negative (the composite twist activates no ramified
indicator) and the sine ratio is already in
\(\mathbb Q(\zeta_{d'})^+\). Averaging by its odd subgroup
forces an odd norm valuation in the real 2-primary field
for this *pair*. When \(p_0,t\equiv3\bmod4\) this field is
just \(\mathbb Q(\sqrt{p_0 t})\). Different companions
may yield different rational primes.

A stronger rational alternative holds in that case. Let
\(q,r\equiv3\bmod4\) be the two primes, put
\(Q=q^i,\ S=r^j\) for their full powers in \(d\), and let
\(E=\mathbb Q(\sqrt{qr})\), \(L=\mathbb Q(\sqrt{-q},\sqrt{-r})\).
For the \(q\)- and \(r\)-primary twists compared to the mixed one,
the rational norm squareclasses of the two projected real
weights are respectively
\[
   D_q=q(q/r),\qquad D_r=-r(q/r).
\]
Here is the norm computation, with \(\alpha(u)=u^{-1}-u\).
On a pure \(q^i\)-factor, the odd norm to the imaginary quadratic
is \(\pm\sqrt{-q}\): its conjugate is minus itself, and its
absolute norm is \(q\) by the cyclotomic unit formula.
Likewise for \(r^j\). Extra pure-factor multiplicities in
projection to \(L\) are odd. For a mixed root \(xy\), with
\(x,y\) primitive \(Q,S\), the relative sine norm over the
\(Q\)-factor is
\[
  \prod_{x\ {\rm primitive}\ Q}\alpha(xy)
       =\frac{\alpha(y^Q)}{\alpha(y^{Q/q})}.
\]
Indeed the numerator product of \(1-x^2 y^2\) is
\(\Phi_Q(y^2)=(1-y^{2Q})/(1-y^{2Q/q})\) and the monomial
prefactor is \(y^{-\varphi(Q)}\). The remaining odd norm to
\(\mathbb Q(\sqrt{-r})\) is \((q/r)\), since the two pure sine
norms are conjugates under the power maps \(Q,Q/q\).
Thus \(N_{L/\mathbb Q(\sqrt{-r})}\) of the mixed projected sine
is \((q/r)\); the corresponding norms of the \(q\)- and \(r\)-
primary projected sines have squareclasses \(q\) and \(-r\).
The real ratios belong to \(E\), and their norms along this
same involution are exactly the two stated rational norms.
This also works inside the larger conductor by choosing the
two-prime subfield and the mixed reference twist as above.

Assume that the **one conductor's** rational norm has even
valuation at every \(\ell>n\). For each of these pair fields
let \(\mathcal C\) consist of rational \(\ell>n\) where the
relative norm to \(E\) has odd valuation at some place.
At a split prime both places must be odd; at an inert prime
one odd place contributes even rational valuation. In both
cases the angular character product at that prime is exactly
\((N_{E/\mathbb Q}w/\ell)\). Thus the two simultaneous equations are
\[
 \prod_{\ell\in\mathcal C}(D_q/\ell)=(R_q/q),\qquad
 \prod_{\ell\in\mathcal C}(D_r/\ell)=(R_r/r).
\]
If \(\ell\) splits in \(E\) and \((-q/\ell)=(-r/\ell)=-1\),
the relative residue degree over \(E\) is even, so it cannot
belong to \(\mathcal C\). Indeed the Frobenius in \(K\) has
even order and the \(E\)-degree is one. At the other split
sector both imaginary labels are \(+1\).

In particular, if the companion is a quadratic residue
modulo the marked prime, the weight's norm squareclass is
minus that marked prime. For example if \((q/r)=+1\) and
\((R_r/r)=-1\), then \(D_r=-r\). The split sector cannot
contribute a negative factor. Under the even rational
valuation hypothesis, an **odd** number of actual \(\ell>n\)
must therefore be inert in \(E\), with
\[
 (-r/\ell)=-1,\qquad (-q/\ell)=+1,\qquad
 v_{\mathfrak q}(N_{K/E}(B))\ \text{odd}.
\]
Equivalently, there is either a rational odd valuation in
this conductor above degree, or a genuine mixed nonsplit
contact with the prescribed orientation and odd relative
depth. No fully split double contact, however labeled or
lifted, can substitute for this second branch. This does not
exclude the mixed branch itself nor any cancellation between
different rational conductor norms. For opposite reciprocity
sign, a split prime with both branches odd can still supply
the mark. Products of only these angular ratios in one pair
field, with square rational norm, have positive high product:
the exponents of the two independent prime norm classes
must both be even. More weights of exactly this type do not
close the rational step without an actual support restriction.

Two exact controls of the inert-only alternative:
\(103041=321^2\) at \(r=107,q=3,R_r=63\), and
\(223729=473^2\) at \(r=43,q=11,R_r=18\).
Both through-degree screens have no primitive contact and
both marked companion symbols are \(+1\). For fast replay
use \(\Phi_{(qr)^2}(X)=\Phi_{qr}(X^{qr})\), reduce modulo the
short harmonic digit, and keep the leading-coefficient
power in the resultant after Euclidean reduction.
The checker also directly tests the two real norm signs via
sine-floor parity in multiple squarefree and nonsquarefree
conductors. For the separate quartic \(25281\) fixture,
the optional **--split-control** checks all 444 fully split
primes of form \(k\cdot25281+1\), \(1\le k\le5000\); none has
a primitive contact. This is bounded negative evidence,
not an exclusion of all fully split primes.

## 6. Actual inert exclusion and full local witness at \(231^2\)

At \(n=53361=231^2\), select the conductor \(d=33\) and
\(E=\mathbb Q(\sqrt{33})\). For \(a=3,b=1\), the nonzero tame
resultant at 11 is \(R_{11}=8\), a nonresidue, and
\((3/11)=+1\). The only unramified contact through degree
is \(p=20857\), with \(H_2\)'s root \(-2\), of order 33.
The unit twist ratio there is
\((1-(-2)^3)/(1-(-2))=3\), a square. This contributes \(+1\)
to the quotient at **any** depth. Thus §3 works also here:
the exact requirement is unit residue at the ramified places
and a trivial lower quotient product away from them, not
absence of lower contacts. Section 5 would force an above-degree
inert mixed prime if the rational packet valuations were all even.

Let \(A=L_nF_n(z)\), with the least common multiple denominator
\(L_n\). It differs from \(B\) by an above-degree unit, so their
valuations agree there. The exact relative norm \(C=N_{K/E}(A)\)
has content 1 in the integral power basis of \(K\).
The computation uses the order-five subgroup and inversion
to form the ten conjugate product modulo \(\Phi_{33}\).
Since \(\mathbb Z[z]\) is the full ring of integers, content
1 excludes an inert prime dividing \(C\): an inert prime of
\(E\) above \(\ell\) is \(\ell\mathcal O_E\), which would put
\(C\) in \(\ell\mathcal O_K\). Therefore there is an odd rational
valuation **above** degree in the conductor-33 norm. The exact
\(1,539,471\)-bit rational norm confirms this separately: only
\(20857^1\) lies through degree, and the remaining integer is
not a square. Three independent modular conjugate-product and
resultant checks corroborate the relative norm.

There is also a direct **full** rational discriminant witness
at the below-degree prime 20857. The complete stationary
polynomial \((X^{53361}-1)/(X-1)\) has exactly one contact with
the leading digit of \(20857F_{53361}\) in the algebraic
closure, namely \(-2\). Its lift modulo \(20857^2\) is
151692959. Horner and independent folding by order 33 both
give normalized divided digit 7591, nonzero. The valuation
of the complete cleared critical product is one; the rational
discriminant has odd valuation since \(n\) is a square and
there are \(n-1\) critical values. This does not identify an
above-degree prime or prove that the above-degree contribution
of the conductor-33 packet avoids all other packets.

Replay: **python3 Yamamura/Research/check_inert_angular_content.py**.
The kernel checks the band and root-order arithmetic; the full
modular harmonic evaluation and integer norm are exact Python.
