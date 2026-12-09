# Actual failure of angular rescue in the 7-only inert sector

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7569409153)),
#396/#493/#496/#497 and the
[partial-inversion jet reduction](../strategies/partial-inversion-jets.md).
The earlier actual failure in #496 occurred under full inversion.
This one occurs when Frobenius fixes the 3-power coordinate and
inverts the 7-power coordinate. It refutes the auxiliary claim
that **every** marked prime in this more narrowly defined inert
sector gives a rational local nonsquare. It does not refute
above-degree-only or split-only rescue.

## Exact marked pair and two opposite angular outcomes

Take \(p=36847\equiv55\bmod63\), \(m=15914\).
In the short log \(H_m=\sum_{j=1}^m X^{j-1}/j\bmod p\),
the complete stationary part for the degrees below is
\[
 S=X^2+11812X+22966.
\]
It is irreducible, and its root has order \(441=9\cdot49\).
Here \(v_3(p-1)=2,\ v_7(p+1)=2\); thus the Frobenius at
the actual stationary orbit fixes the primitive ninth root
and inverts the primitive 49th root. At the associated
\(63\)-root \(w=z^7\) the two real periods \(\eta,\sigma\eta\)
are \(22410,31817\), with \(b_2\)-values \(4887,25980\)
for the \(b_2\) of #496. The quotient has negative symbol
at \(p\). In the inert orientation this is exactly the
residue character of the actual probe \(\xi/\sigma\xi\),
since the finite residue-field norm is the character transfer.

\[
\begin{array}{c|c|r|r|r|r|r|c}
a&b&e&r&\text{complement}&\text{stationary norm}&
          \text{product}&\text{rational local class}\\ \hline
130&102&64&14093&12561&6977&15931&\text{square}\\
869&36&194&8324&22070&8181&4370&\text{nonsquare}
\end{array}
\]

Both \(n=3^{2a}7^{2b}\) are exact Q3 odd squares, and in
both the unique stationary orbit has degree two and depth
one. Here \(e=\lfloor\log_p n\rfloor\),
\(r=\lfloor n/p^{e-1}\rfloor-mp\), verified by integer
division, and the first normalized coefficients in the
quadratic orbit are respectively \((9204,1349)\) and
\((7070,4733)\). In the square row the paired partial
jet digits of the actual \(P,D\) are \((13963,18067)\),
and the scalar \(R,R',R''\) digits are
\((28005,15824,31181)\), independently giving depth one.
The rational valuation is even in both rows. The marked
prime is a successful **angular** witness only in the second.

## How to reproduce without constructing a degree-\(n\) polynomial

All possible active conductors divide \(3^{10}7^6\) here,
independently of the sizes of \(a,b\): the residue degree
is at most \(\deg H_m=15913\), and is a multiple of
\(3^{\max(v_3(d)-2,0)}\) and of
\(2\cdot7^{\max(v_7(d)-2,0)}\) when \(7\mid d\).
Hence one exact finite-field gcd of \(H_m\) with
\(X^{3^{10}7^6}-1\), computed by modular powering,
suffices to verify \(S\) for both seeds.

For the complementary unit, normalize \(H_m\) to monic
and write it \(S H_0\). Its leading coefficient would
be raised to an even exponent in the complementary
product. On \(H_0\), compute \(G_n/S\bmod H_0\)
using the remainder of \(X^n-1\) modulo
\((X-1)H_0\), then divide by \(X-1\) and invert \(S\).
On \(S\) use
\(G_n'/S'=n/(X(X-1)S')\). The two finite resultants
give the table. Frobenius permutes the nonsingular roots
in the normalized harmonic reduction; its extra monomial
factor has odd order and is therefore square.

For the stationary unit modulo \(p^2\), let \(z\)
be the unramified lift in the quadratic quotient and
\(w=z^{p^{e-1}}\). Only denominator indices \(k p^{e-1}\)
survive, \(1\le k\le mp+r\). Grouping the \(k\)'s in
blocks of length \(p\) gives the exact formula
\[
 \sum_{i=1}^m\frac{w^{pi}}{i}
 +p\left(\sum_{i=0}^{m-1}w^{pi}\right)
     \left(\sum_{j=1}^{p-1}\frac{w^j}{j}\right)
 +p\,w^{pm}\sum_{j=1}^r\frac{w^j}{j}\pmod{p^2}.
\]
The constant is zero modulo \(p^2\) because \(e\ge2\).
Reduce the geometric exponents modulo 441, divide the
computed nonzero coefficients by \(p\), and take the
quadratic residue-field norm. The discriminant scale
\(p^{e(n-1)}\), the factor \(n\), and the discriminant
sign contribute no squareclass for these odd squares.
Run `python3 Yamamura/Research/check_partial_inert_squareclass.py`
with python-flint 0.9 and SymPy 1.14; Lean checks the
finite symbol arithmetic, not the full field reduction.

Each behavior occurs infinitely often. Fix \(a\) at its
seed and preserve \(n\) modulo
\(T=p\,\operatorname{ord}(X\bmod (X-1)H_m)\), with
the order in this finite unit group. Its 7-valuation is
at most 6: the nilpotent unit kernel is a \(p\)-group
and each residue-field order divides \(p^f-1\) with
\(f\le15914\); the 7-adic valuation is zero for odd \(f\)
and \(2+v_7(f/2)\) otherwise. Thus a progression in \(b\)
through the seed keeps \(n\bmod T\) (both seed 7-powers
are far above the stable range). Along that progression
the two logarithmic phases return to the strict Q3 and
\(m,r\) windows arbitrarily often. The stationary norm
does not see the parity of \(e-1\), because the two
power choices at the orbit are Frobenius conjugate.
This is failure of a **local shortcut**, not a square
rational discriminant.
