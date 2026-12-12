# Quadratic descent: a scalar-content obstruction to the full square

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1) ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7644022817)),
[#689](https://github.com/porarrirr/yamamura-conjecture/pull/689), [#712](https://github.com/porarrirr/yamamura-conjecture/pull/712),
[#715](https://github.com/porarrirr/yamamura-conjecture/pull/715), [#716](https://github.com/porarrirr/yamamura-conjecture/pull/716).
Exploration, no target or graph change.

The basic obstruction here is a rational squareclass that can be
read from a **single integer content**, not an auxiliary cubic
unit or a fixed bank of tested primes. It applies to all powers
\(n=q^{2a}\) in strict Q3 with prime \(q\equiv17\bmod24\).

## The scalar that any square counterexample must carry

Let \(E=\mathbb Q(\sqrt q)\subset\mathbb Q(\zeta_q)\),
\(K_j=\mathbb Q(\zeta_{q^j})\), \(L=\operatorname{lcm}(1,\ldots,n)\),
and \(A=LF_n\). Put
\[
 D=\prod_{j=1}^{2a}N_{K_j/E}\bigl(A(\zeta_{q^j})\bigr).
\]
The two real values of \(D\) are positive, by pairing complex
conjugates. Its rational norm \(W\) is the **full** cleared
critical resultant, in the discriminant squareclass.

The two places of \(E\) over 2 are copies of \(\mathbb Q_2\).
At both places \(D\) is a unit congruent to 5 modulo 8.
To see this, use the normalized inverse-pair congruence of #693:
for \(M\) the greatest power of two below the degree,
\(x=z^{M/4}\), \(b(z)=MF_n(z)z^{-M}\), one has
\[
 b(z)b(z^{-1})\equiv
 1+4(x^3+x^{-3}+x^4+x^{-4})\pmod8 .
\]
The norm in each relative orbit pairs \(z,z^{-1}\), since
\(-1\) is a quadratic residue modulo \(q\). The odd clearing
scalar is raised to even degree, and the \(z^M\) terms
multiply to 1. At conductor \(q\), the two sums for exponent
3 and exponent 4 run over opposite quadratic cosets, because
\(q\equiv17\bmod24\) implies \(2\) is a square and \(3\) a
nonsquare modulo \(q\). Thus their sum is the total primitive
root sum \(-1\), giving 5. At every higher conductor the
coset contains full lift fibres; both exponent sums vanish
by a geometric progression on such a fibre. This part uses
the actual harmonic coefficients but no search.

Write
\[
 D=t_0+v_0\sqrt q,\qquad g=\gcd(t_0,v_0)>0.
\]
Here \(t_0,v_0\) really are integers: a priori they are
half-integers, but the sum and difference of the two
dyadic values are \(2\bmod8\) and \(0\bmod8\), respectively,
and \(\sqrt q\) is a dyadic unit. In fact \(t_0\) is odd
and \(4\mid v_0\), so \(g\) is odd. Also \(q\nmid t_0\).
Indeed \(n=q^{2a}\) has a single leading term modulo \(q\)
after clearing, \((L/q^{2a})X^n\). At the unique prime of
any \(K_j\) over \(q\), this is a unit; hence \(D\) is a
unit at the ramified prime of \(E\) and its reduction
there is \(t_0\).

**Necessary condition:** if \(W\) is square, then
\[
          D/g=(u+v\sqrt q)^2\quad (u,v\in\mathbb Z),
                  \qquad g\equiv5\pmod8 .
\]
This statement follows just by factoring integers. Set
\(t=t_0/g,\ w=v_0/g\), so \(t\) is odd, \(w\) is even,
\(\gcd(t,w)=1\), and \(q\nmid t\). If \(W\) is square then
\(t^2-qw^2=b^2\) for an odd integer \(b>0\).
Here \(t\ge b\), since both real branches are positive.
If \(w=0\) the primitive element is 1. Otherwise
\((t+b)/2,(t-b)/2\) are positive coprime integers:
a prime dividing both \(t\) and \(b\) would divide
\(q w^2\), contrary to \(q\nmid t\) and coprimality.
The product of these two integers is \(q(w/2)^2\).
Since \(q\) is prime, one is a square \(u^2\) and the
other \(qv^2\). Choose the sign of \(v\) to match \(w\);
then \(t=u^2+qv^2,\ w=2uv\), as claimed. The converse
also holds, by taking the norm. Comparing dyadic units
of \(D/g\) proves the displayed congruence for the
scalar content.

An equivalent squareclass identity, not requiring integer
factorization, is
\[
   D\bigl(\operatorname{Tr}D+2\sqrt W\bigr)
                  =(D+\sqrt W)^2
\]
under the square hypothesis. The primitive-content
version avoids extracting \(\sqrt W\) before testing.

## What prime a square counterexample would have to provide

Since \(g\equiv5\bmod8\), at least one odd prime \(p\)
occurs in \(g\) to odd exponent and satisfies
\((2/p)=-1\). Such a \(p\) is distinct from \(q\).
All odd-depth valuations of \(D\) agree with those of
the scalar \(g\) under the square hypothesis.

If \(p\) is inert in \(E\), the element \(p\bmod q\)
has full 2-primary order in the cyclic group. As
\(8\mid q-1\), its residue degree in \(K_j\) divided
by 2 is still even. Thus all relative norm valuations
in \(E\) are even, contradicting the odd exponent
of \(g\) at \(p\). If \(p\) splits in \(E\) but has
even order modulo \(q\), every relative residue
degree in the norms is again even. Therefore a square
counterexample requires
\[
 p\ne2,q,\quad p\equiv3\text{ or }5\pmod8,\quad
 \operatorname{ord}_q(p)\ {\rm odd},\quad
 v_{\mathfrak p_1}(D),v_{\mathfrak p_2}(D)\ {\rm both\ odd}.
\]
All conductors are combined before testing the two
branches. A subsidiary sharpening: either a prime
of odd content exponent is \(5\bmod8\), or there
are two such primes, one \(3\bmod8\) and one \(7\bmod8\).
This follows by multiplying the odd-exponent residues
in the unit group modulo 8. The theorem gives a direct
global test on \(g\), not a proof that the required
marked prime cannot exist.

## A quadratic two-label gate at \(113^2\)

The direct lower-degree checks at \(q=41,113,233\)
test respectively \(5,10,17\) eligible gcds after
discarding primes with insufficient leading harmonic
degree. They find just one contact each:
\[
 (q,p,x,\text{divided digit})=(41,83,70,15),\
 (113,227,136,105),\ (233,467,256,26).
\]
The gcd with all nonidentity critical roots is linear
in each case; the divided digit comes from direct
evaluation modulo \(p^2\) at the Teichmüller lift.
Thus each is a full rational valuation-one witness,
independently of the abstract obstruction. This
does not assert a theorem for every safe-prime pair.

For \(n=113^2\), suppose instead one tries to exclude
the hypothetical square-compatible marked prime
uniformly by Frobenius support. It is above the
degree, since the sole possible below-degree contact
cannot meet two branches. Write \(q=113\), \(K=K_1\),
and suppose its order grows by \(q\) from \(q\) to
\(q^2\). At an upper critical root \(z\) let \(y=z^q\).
Its minimal polynomial over the lower residue field
is \(X^q-y\); thus upper vanishing forces the
constant row
\[
 B(Y)=q L_q+\sum_{j=1}^q (L_q/j)Y^j
\]
to vanish at \(y\), where \(L_q=\operatorname{lcm}(1,\ldots,q)\).
The branch label is preserved by restriction from
\(q^2\) to \(q\). For \(C_A=N_{K/E}(A(\zeta_q))\) and
\(C_B=N_{K/E}(B(\zeta_q))\), the exact rational results are
\[
 \gcd(N(C_A),\operatorname{Tr}C_A)=1,\quad
 \gcd(N(C_B),\operatorname{Tr}C_B)=1,\quad
 \gcd(N(C_A),N(C_B))=227 .
\]
At a split prime, two active branches within either packet
would divide its norm and trace. Cross-packet activation
would divide 227, which is below the degree. Thus in the
relative-growth case two branches are impossible.
Two fixed-field moments independently give gcd 1 at
order-seven primes for the lower conductor and the
short upper row. The remaining hypothetical class at
\(113^2\) has \(p^7=1\bmod113^2\), \(p>113^2\),
\(p\equiv3,5\bmod8\); when its order is 7, both odd
branches must come from the upper conductor. This is
the exact split-lift obstacle, not an assumption of
independence of the two branches.

## Replay and next proof obligation

    python3 Yamamura/Research/check_quadratic_rational_descent.py --gate
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The Python checker independently multiplies the
normalized units in the dyadic unramified ring at the
three fixed primes \(q\). It computes the exact norm
and trace by cyclic norm doubling over the half-degree
real subfield, and the moment norms in the order-seven
fixed field. It does not form the full top relative
norm or search primes above the degree. Lean checks
the norm-square descent identity, the coprime square
factorization in the primitive integer argument, and
the product parity data used in the gate. The
number-field assembly is the written proof above.

A useful next target is a structural calculation of the
odd content of the upper quadratic norm in the stable-lift
classes, or a way to prove it cannot carry the required
\(5\bmod8\) residue. The present theorem replaces the
square question by this single necessary arithmetic
condition in these prime-power families; it does not yet
settle arbitrary Q3 odd squares.

## The genuine square-local collision at \(953^2\)

The strongest tempting **local** shortcut is false. At the actual
strict-Q3 degree \(n=953^2=908209\), \(p=1907=2\cdot953+1\)
has \(p\equiv3\bmod8\) and order one modulo 953.
The full first harmonic gcd on the nonidentity critical roots
is \(X^2+1259X+268\), with roots 1461 and 1094. Relative to
the generator \(4\) of the order-953 group in \(\mathbb F_p^*\),
their exponents are 699 and 384, a quadratic residue and a
nonresidue modulo 953, respectively. Thus these are exactly
two **opposite** quadratic branches, not two points in one.

The respective Teichmüller lifts modulo \(p^2\) are 1542317
and 2255168; the divided digits of \(pF_n\) are 551 and 404,
so each full branch has depth one at \(p\). The product of
the regular units is 1662, computed by removing the two
critical factors before the small harmonic resultant.
The full rational unit after dividing off valuation two is
\[
        1662\cdot551\cdot404\equiv313=816^2\pmod {1907}.
\]
Thus the full discriminant is square in \(\mathbb Q_{1907}\).
It even supplies the \((-,+)\) Hasse pair of #693:
in the valuation-odd block the sign input is
\(-551\cdot404\), a nonresidue, and the additional factor
\((1-1461)(1-1094)=1528\bmod p\) flips the sign.
This is not a rational-square counterexample: an independent
exact witness at 19 uses the \(19^4\)-normalized resultant,
whose unit is 12 modulo 19, a nonresidue. The \(p=1907\)
example shows the need for the **global content residue**,
rather than a blanket exclusion of locally square, opposite
branches.

There is a concrete new global constraint at this very degree.
Since \(v_{1907}(g)=1\), if the rational discriminant were
square, \(g/1907\equiv7\bmod8\). Therefore either a different
odd-exponent content prime is \(7\bmod8\), or there are two
different new odd-exponent content primes, one \(3\bmod8\)
and one \(5\bmod8\). Every such content prime has odd order
modulo 953 under the square hypothesis, as in the residue
degree argument (it applies to every odd exponent of \(g\)).
For this single degree an exact first harmonic cutoff and
gcd test checks all eligible below-degree primes of these
types: 129 gcds in the \(3,7\) rows and 78 in the \(5\)
row. The only contact is 1907. Thus the required new
collision prime, or both primes in the second alternative,
must be **above the degree**. None was searched for above it.

## The content condition and the global Hasse sign are independent tests

Let \(U_p\) be the full critical trace form of #693 with
weight \(A\), at the rational prime \(p\), and use the odd
scalar content \(g\) above. Under the square hypothesis
define the residual sign
\[
       R_p=\epsilon_p(U_p)(g,-1)_p\qquad(p\text{ odd}).
\]
Then \(\prod_{p\ {\rm odd}}R_p=-1\): the first product is
\(-1\) by #693 and the second is \((-1/g)=+1\) since
\(g\equiv5\bmod8\). In particular the Hasse information
does not disappear when the scalar-content requirement
is imposed.

At a prime splitting in \(E\), this residual is the
product of the Hasse signs **inside the two branches**.
Indeed define the relative trace form
\(\bigperp_j \operatorname{Tr}_{K_j/E}(A_j t^2)\).
Its determinant has class \(D\) over \(E\): the untwisted
trace determinants of all \(K_j/E\) have the same
squareclass (their cyclic Galois groups have the same
unique quadratic subextension over \(E\)), and there
are an even number of layers. At a split rational
prime the two branch determinants therefore have
class \(g\) under the square hypothesis. Their cross
Hilbert symbol is \((g,g)=(g,-1)\), giving the
assertion. For two simple split contacts, one per
branch, the residual is the quadratic character of
the product of their divided units. At \(953^2,p=1907\)
that residual is \(+1\): both the full Hasse sign and
the cross term are \(-1\).

For these prime-power degrees \(R_q=+1\). All the
\(A_j\) are square-equivalent to the same scalar unit
\(\lambda=L/q^{2a}\) locally at \(q\), by their
residue-one ratios. Trace down to \(K_1\) on layer \(j\)
gives a line of weight \(q^{j-1}\lambda\) and
hyperbolic planes, using the basis powers of the
primitive \(q^j\)th root (as in #705). After transfer,
the planes have determinant square and Hasse sign
one because \(-1\) is a square at \(q\). In the tame
basis with uniformizer \(\pi^{q-1}=-q\), the two
unpaired lines have weights \((q-1)q^{j-1}\lambda\)
and \(-q\) times that weight. Their determinant has
class \(q\), and their Hasse sign is \((\lambda/q)\).
Both the repeated signs over \(2a\) layers and the
cross terms \((q,q)_q\) are positive. Also \(q\nmid g\).

Thus a rational square at \(953^2\) would require
another actual collision with residual Hasse sign
negative; the low square-local packet at 1907 cannot
supply it. This angular requirement and the above-degree
scalar-content companion requirement are separate:
this proof does not assert they occur at the same prime.

## End-to-end global content control at \(41^2\)

The optional flag below also computes the actual \(D\) over
the quadratic field at \(41^2\), obtaining \(g=1\).
The two integer coefficients have 2,048,003 and 2,048,001
bits. Thus the global content test **by itself** proves
non-squareness at this control, without using the
independently known local witness at 83.

    python3 Yamamura/Research/check_quadratic_rational_descent.py --global-41

This is a deterministic relative norm, not a search for
primes. First take the norm on the order-41 kernel in
\(K_{41^2}\) using cyclic block doubling, with products
folded modulo \(X^{41^2}-1\) and reduced modulo
\(\Phi_{41^2}\). The invariant result is in \(X^{41}\),
so compress it to \(K_{41}\) before taking the two
half-degree norms to \(E\). The coefficient conversion
uses the quadratic periods \((-1\pm\sqrt{41})/2\).
Three independent modular Sylvester resultant checks
validate the norm of the resulting \(D\); none are used
as witness primes. It is not claimed that the full
content calculation scales to \(113^2\) or \(953^2\)
with the same resources.
