# Force a marked odd branch after combining all cyclotomic conductors

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1) ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7643516783)),
[#689](https://github.com/porarrirr/yamamura-conjecture/pull/689), [#693](https://github.com/porarrirr/yamamura-conjecture/pull/693), [#705](https://github.com/porarrirr/yamamura-conjecture/pull/705), [#707](https://github.com/porarrirr/yamamura-conjecture/pull/707). Exploration, no target or selected-route change.

The compulsory ideal in #689 can have even residue degree, or disappear
when other conductors are combined. Here the reciprocity source instead
lives in a **single real cubic field, after combining the squareclasses
from every conductor**. It forces an odd valuation at one of three
degree-one places in that field, at a rational prime of odd residue
degree in the relevant cyclotomic layers. No seed prime is assumed.

## Statement

Let \(n=s^2>1\) be odd and in strict Q3, \(d=\operatorname{rad}(n)\),
and \(K_j=\mathbb Q(\zeta_j)\). Assume there is a **primitive cubic
character of conductor \(d\)** with \(\chi(2)=1,\ \chi(3)\ne1\).
In particular every prime dividing \(d\) is \(1\bmod3\).
Let \(E=K_d^{\ker\chi}\) be the real cyclic cubic field. Assume
there is an integer \(\beta\in E\) generating an odd power of
exactly one of the three primes of \(E\) above 2. This
condition is certified explicitly at \(d=31,91,223\) below.

Let \(L=\operatorname{lcm}(1,\ldots,n)\), \(A=LF_n\),
\(A_j=A(\zeta_j)\), and define
\[
 U=\prod_{\substack{j\mid n\\d\mid j}} N_{K_j/E}(A_j),\qquad
 V=\prod_{\substack{j\mid n,\ j>1\\d\nmid j}}N_{K_j/\mathbb Q}(A_j),
 \qquad D_E=UV\in E.
\]
The empty product is 1. The first product uses \(E\subset K_j\).
All three elements are positive at the real places. If \(W\)
is the full cleared critical resultant, then
\(N_{E/\mathbb Q}(D_E)=W V^2\). Thus this is the **actual full
rational discriminant squareclass**, not just one conductor.

There is a fixed ratio \(C\) of two conjugates of \(\beta\)
and an odd rational prime \(p\nmid d\), splitting in \(E\)
and with \(\operatorname{ord}_d(p)\) odd, for which
\[
 \sum_{\mathfrak p\mid p}
   v_{\mathfrak p}(D_E)\,\chi_{\mathfrak p}^{(2)}(C)
   =1\pmod2 .
\]
The superscript 2 denotes the quadratic **bit** (1 on
nonsquares), distinct from the cubic character \(\chi\).
In particular, if the rational discriminant is square,
**exactly two of the three branches have odd valuation**.
The two odd valuation branches cannot be the two negative
quadratic-character branches of \(C\): the even branch
must carry negative character. This locates an exact
square-compatible cancellation after combining conductors,
and does not declare it impossible.

## 1. The cubic dyadic profile

Write \(H=\ker\chi\). Choose the generator of \(\operatorname{Gal}(E/\mathbb Q)\)
induced by 3 and put
\(\eta_i=\sum_{u\in3^iH}\zeta_d^u\). The three periods satisfy
\[
 \sum_i\eta_i=\mu(d),\qquad
 \sum_i\eta_i^2=(1+2d)/3,\qquad
 \sum_{i<j}\eta_i\eta_j=(1-d)/3 .
\]
Here \(d\) is squarefree. To obtain the middle equality write it
as \(\sum_{t\in H}c_d(1+t)\), where \(c_d\) is the Ramanujan sum.
The indicator of \(H\) is \((1+\chi+\bar\chi)/3\).
The trivial term is \(\mu(d)^2=1\). Each nontrivial term is
\(\tau_d(\chi)\tau_d(\bar\chi)=d\), by expanding \(c_d\) and
changing variables by a unit. For clarity, CRT factors this
product into the products at the primes dividing \(d\); any
unit twists cancel. At a prime \(r\), the character is
nontrivial by primitivity. On substituting one Gauss-sum
variable as a multiple of the other, the inner additive sum
is \(r-1\) at multiplier \(-1\) and \(-1\) elsewhere, giving
\(r\chi(-1)=r\). The third equality now follows by squaring
the first. Since \(d\equiv1\bmod6\), the pair-product sum is
even. All period residues at a dyadic place of \(E\) are in
\(\mathbb F_2\), since 2 splits there. They are **exactly one
1 and two 0s**, as their sum is 1 and pair-product sum 0.
The one-hot pattern is cyclically permuted as the place moves.

At a nonidentity \(n\)-th root \(z\), set
\(M=2^{\lfloor\log_2 n\rfloor}\), \(x=z^{M/4}\),
and \(b(z)=MF_n(z)z^{-M}\). The six denominators of highest
dyadic valuation give, as in #693,
\[
 b(z)=1+2(x^{-2}-x^2)+4(x^{-3}+x^{-1}+x)\pmod8,\qquad
 b(z)b(z^{-1})=1+4(x^3+x^{-3}+x^4+x^{-4})\pmod8 .
\]
In every relative norm down to \(E\), roots occur in inverse
pairs because \(-1\in H\). The odd scalar \(L/M\) has even
power and contributes a square; the \(z^M\) factors pair to 1.
The coefficient of 4 in the product over the pairs in a
relative orbit is the sum of \(x^3+x^4\) over the full orbit.

At conductor \(d\) that coefficient is
\(\eta_i+\eta_{i+1}\) modulo 2, since both \(M/4\) and 4
are powers of 2 in \(H\) and 3 labels the next coset.
For any \(j>d\) with \(d\mid j\mid n\), each of those power
sums is **zero**: group the full \(j/d\)-element lifts of
each residue of the coset, all units since \(j\) has the
same radical. The geometric progression has ratio of order
\(j/d>1\) for both exponents 3 and 4, because every prime
dividing \(j\) is \(1\bmod3\) and odd. This vanishing holds
in each local coset, not only in their total.

Thus the three units \(U\) at 2 have the squareclass profile
\(5,5,1\) in some cyclic order, independent of the powers in
\(n\). Choose the ratio \(C\) of two conjugates of \(\beta\)
to have odd valuation at one of the 5 places and at the
1 place. The ratio has norm 1. The rational factor \(V\)
contributes trivially to the **product** of dyadic symbols
against \(C\), since all three dyadic places are \(\mathbb Q_2\)
and the product of the three conjugate arguments \(C\) is 1.
It need not be individually square in those completions.

## 2. Reciprocity removes the even-residue alternative

A unit \(1+4u\) in \(\mathbb Q_2\) is square or generates the
unramified quadratic extension according as \(u\bmod2\) is 0
or 1, by the Artin–Schreier reduction for
\((1+\sqrt{1+4u})/2\). Its Hilbert symbol against an element
of valuation \(v\) is \((-1)^{uv}\). Thus the product of
\((D_E,C)\) over 2 is \(-1\). All real symbols are positive
because \(D_E\) is totally positive (the norm from each
complex conjugate pair is positive). An odd prime therefore
gives a negative product.

At every odd place \(C\) is a unit. If the prime is
inert in \(E\), the two conjugates in \(C\) have the same
quadratic character in the residue field, by Frobenius.
For a prime dividing \(d\), the nontrivial local cubic
character implies total ramification in \(E\), so the
residue characters likewise agree. This leaves split
rational primes \(p\nmid d\). At one of these, if
\(\operatorname{ord}_d(p)\) is even, then the residue
degree in every \(K_j\) for \(d\mid j\mid n\) is even
(the extension of the order on passing to higher prime
powers has odd ratio). Each valuation of the norm \(U\)
at a degree-one place of \(E\) is then even. The three
valuation parities of the scalar \(V\) are identical, and
the sum of the three quadratic bits of \(C\) is 0, by its
norm 1. Hence such a prime contributes no negative row.
The remaining primes give the statement.

At a split prime the valuation of \(N_{E/\mathbb Q} D_E\)
is the sum of the three branch valuations. The negative
row has nonzero valuation parity vector, so square norm
forces exactly two odd branches. Two even nonzero bit
vectors of length three have odd dot product exactly
when different. This is the stated branch obstruction.

## 3. Explicit dyadic primes and one exact support cut

In the table \(B\) is the chosen \(\beta\), \(N(B)\) its
signed cubic norm. The 91-field uses the product of the
cubic characters on 7 and 13 (inverted to label 3 as the
next period), with generators 3 and 2 respectively.

| Conductor \(d\) | \(B\) | \(N(B)\) | Example strict-Q3 degree |
|---|---|---:|---:|
| 31 | \(1+\eta_0\) | \(-2\) | \(31^6\) |
| 91 | \(1+2\eta_0+\eta_2\) | \(8\) | \(637^2=7^4\,13^2\) |
| 223 | \(1-\eta_0-2\eta_1\) | \(8\) | \(223^2=49729\) |

Both requested cubic residue facts are exact finite checks.
In each row \(B\bmod2\) vanishes at just one place by
one-hotness, and its norm gives the odd depth (1 or 3)
with no other prime divisors. The period multiplication
table is small: count \(u+v\) for \(u\in 3^iH,v\in3^jH\)
using outputs \(0,1,3,9\). For 91 also count 7 and 13 for
the nonunit strata; the kernel \(H\) projects onto each
full local unit group, and the two geometric sums there
are both \(-1\). Substitute \(\eta_2=\mu(d)-\eta_0-\eta_1\)
and multiply the three conjugates of \(B\). The included
Lean module checks these counts and signed norms.
These examples apply to infinitely many Q3 degrees per
row: vary the even exponent of a single prime, keeping
the other primes present, and use density of the irrational
rotation \(2\log_2 q\).

In particular at \(223^2\), \(p\) must have order 1 or 37
modulo 223. For \(p\le n,\ p\ne223\) write \(P\) for the
top \(p\)-power and \(b=\lfloor n/P\rfloor\).
The first harmonic digit is \(H_b(z^P)\),
\(H_b(X)=\sum_{i=1}^b X^i/i\). After removing the monomial
its degree is \(b-1\), a bound on the residue degree of a
contact. For the remaining 44 eligible primes of degree
bound at least the required order, exact gcds with
\(X^n-1\) confirm there is no nonidentity critical contact.
Thus the forced rational prime is above the degree for
\(223^2\). No primes above the degree are searched.

## Replay and open step

    python3 Yamamura/Research/check_cubic_dyadic_activation.py --below-degree
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The checker independently multiplies normalized units in
unramified dyadic polynomial rings, verifies higher-coset
vanishing, and evaluates all three signed norms in the
cyclotomic integral rings. Lean verifies the period
tables, norm algebra, one-hot branch criterion, geometric
cancellation and parity of the square-compatible row;
Hilbert reciprocity and the local/global assembly are
written mathematics.

The remaining step is to rule out the two odd branches
and their different character pair for the actual harmonic
values, or otherwise force odd rational parity. Even
for these families this proof allows that cancellation.
General radicals may not admit a primitive cubic
character with the required local labels or a dyadic
generator of the stated kind.

## A fixed quartic test for the activating primes

One can identify the required nontrivial character branch
without constructing \(E\) at the prime. Let \(B_i\) be
the three conjugates of \(\beta\) and \(\delta_i=B_iB_{i+1}\).
Their product is \(N(\beta)^2\). Each \(\delta_i\) has odd
valuation at two of the three dyadic places, with distinct
supports, so their classes span a rank-two Kummer group.
Choose square roots \(u,v,w\) with \(uvw=N(\beta)\). The
four sign choices with positive sign-product give the four
values \(u+v+w,u-v-w,-u+v-w,-u-v+w\). Their polynomial is
\[
 T^4-2S T^2-8N T+S^2-4N\operatorname{Tr}(\beta),
 \qquad S=\sum_iB_iB_{i+1},\qquad N=N(\beta).
\]
At a prime splitting in \(E\) and outside the polynomial
discriminant, all four roots are defined over \(\mathbb F_p\)
if all \(\delta_i\) are squares there. Otherwise Frobenius
flips exactly two signs and the quartic factors as two
irreducible quadratics. A negative quadratic bit for \(C\)
at any cubic branch requires the latter situation, since
the ratio is square-equivalent to one of the \(\delta_i\).
Thus the forced primes, away from the listed small factors,
lie in this precise quartic splitting class.

| \(d\) | Quartic | Polynomial discriminant |
|---|---|---|
| 31 | \(T^4+18T^2+16T+97\) | \(2^{16}31^2\) |
| 91 | \(T^4+158T^2-64T+6049\) | \(2^{26}91^2\) |
| 223 | \(T^4+422T^2-64T+44329\) | \(2^{22}7^2 223^2\) |

The coefficient and discriminant checks are exact. The
quartic identity itself is in Lean. At \(223^2\) every
activating prime exceeds the degree, so none of the
exceptions in its discriminant need be retained. The
quartic condition is a necessary condition, not a proof
that a prime in the class has a contact.

For a single concrete degree the remaining collision screen
can be stated as a cubic pencil. Write
\(N_{E/\mathbb Q}(D_E+T)=N_{E/\mathbb Q}(D_E)+J_E T+
\operatorname{Tr}_{E/\mathbb Q}(D_E)T^2+T^3\).
At a split prime, the reduction is the product of the
three local factors, so a square-compatible activated prime
divides both \(N(D_E)\) and \(J_E\). For \(223^2\) it also
exceeds the degree and belongs to the displayed quartic
class. Screening that specific gcd, or giving a direct
harmonic exclusion for its marked primes, is a sufficient
next target; the present proof does not assume the gcd is
one or expand the high-degree relative norm.

## Remove the class-group hypothesis at every sufficiently large degree

The fixed dyadic S-unit is convenient but is not essential in the
large-degree theorem. For every **fixed** admissible radical \(d\)
and cubic character as in the statement, the same odd-branch and
two-branch square-case conclusions hold for **all sufficiently
large Q3 odd squares of radical \(d\)**, without any restriction
on the cubic class group.

Fix a place \(\mathfrak l_0\) over 2. Apply the
[Chebotarev prime number theorem](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf)
to the Hilbert class field of \(E\) over \(E\).
The primes of \(E\) in the ideal class
\([\mathfrak l_0]^{-1}\) have positive prime-ideal density with
the prime number theorem asymptotic, by the Artin ideal-class
isomorphism. In \((n/2,n]\) in norm, those of residue degree
greater than one contribute only \(O(\sqrt n)\) (the field
degree is 3). Thus for all sufficiently large \(n\) there is
a degree-one \(\mathfrak r\) in that inverse class, above a
rational prime \(p_0\in(n/2,n]\). As \(E/\mathbb Q\) is
Galois, \(p_0\) splits in \(E\). The integral ideal
\(\mathfrak l_0\mathfrak r\) is principal; choose a generator
\(\beta_n\). Its three dyadic valuations are \(1,0,0\) in
some order, just as required. A ratio of conjugates now
has an additional possible support prime \(p_0\).

**That extra support contributes nothing.** At \(p_0\) the
polynomial \(p_0 F_n\) is \(X^{p_0}\) modulo \(p_0\):
there is a single positive multiple of \(p_0\) in the
degree range, and \(p_0^2>n\). The ratio \(L/p_0\) is
a unit. Every relative orbit of roots in a conductor
containing \(d\) contains inverse pairs, so the norm of
that monomial is 1 and the norm of the clearing unit is
an even power locally at each of the three branches.
For the other conductors the same holds for their full
rational norms. Consequently \(D_E\) is a unit with
nonzero square residue at **each** place above \(p_0\),
not just after taking its rational norm. It is locally
square there by Hensel, so every Hilbert symbol against the
ratio of conjugates of \(\beta_n\) is positive even if the
ratio has nonzero valuation. The dyadic source and every
other step of the argument are unchanged.

This quantitative scope is per fixed \(E\): no bound uniform
in the radical \(d\) is established. The three displayed
fixed probes still apply without a size cutoff, and it is
those fixed probes that give the three fixed quartics
above. The class-field argument requires neither constructing
the auxiliary prime nor testing primes for the discriminant
witness; it moves arbitrary ideal-class support to a place
where the harmonic polynomial is forced to give no response.
