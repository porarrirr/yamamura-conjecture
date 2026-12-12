# A quadratic-content obstruction for strict-Q3 prime squares

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7653552347).
For \(n=q^2\) in strict Q3 with \(q\equiv3\bmod4\), a square
harmonic discriminant forces **one explicit Jacobi symbol of
quadratic content to be \(-1\)**. This is a smaller, global
necessary condition, not a complete exclusion. It does not
require angular units at any odd cancellation prime, and
the proof below uses an elementary squareclass argument
instead of Hilbert-symbol transfer. Compare the finer
packetwise constraints in [#804](https://github.com/porarrirr/yamamura-conjecture/pull/804)
and the proper-minor approach in [#805](https://github.com/porarrirr/yamamura-conjecture/pull/805).

Let \(K_d=\mathbb Q(\zeta_d)\), for \(d=q,q^2\), and
\(k=\mathbb Q(\sqrt{-q})\subset K_q\subset K_{q^2}\).
Write
\[
 A(X)=L_nF_n(X),\qquad
 C=N_{K_q/k}(A(\zeta_q))\,N_{K_{q^2}/k}(A(\zeta_{q^2}))
       =a+b\eta,\qquad
 \eta=\frac{-1+\sqrt{-q}}2,\quad g=\gcd(|a|,|b|)>0.
\]
Here \(C\ne0\), by the separability of \(F_n\) and
the exact derivative \(F_n'=(X^n-1)/(X-1)\).
Any choice of the common conjugate convention for the Gauss
period gives the same positive basis content \(g\).
By transitivity, \(N_{k/\mathbb Q}(C)=W\) is the stationary
resultant, in the rational squareclass of the discriminant
for odd square \(n\).
The new condition is
\[
             W\in\mathbb Q^{\times2}\quad\Longrightarrow\quad
             \boxed{\left(\frac qg\right)=-1}.
             \tag{1}
\]
In particular \(g=1\), any square \(g\), or a Jacobi \(+1\)
certificate for \(g\), eliminates the simultaneous locally
square scenario under a putative square discriminant.

## The two special congruences for the actual coefficients

Let \(M\) be the largest power of 2 below \(n\); strict Q3 gives
\(3M/2<n<7M/4\), and
\[
 A(X)\equiv \lambda X^M[1+2(X^{-M/2}+X^{M/2})]\pmod4,
 \qquad \lambda=L_n/M .
\]
This is in the Laurent ring; its three terms come from the
only indices with \(2\)-adic order within one of the maximum.
For \(d=q,q^2\), the relative norm to \(k\) multiplies the
conjugates indexed by the squares in \((\mathbb Z/d)^\times\).
Their exponents sum to zero modulo \(d\): multiplication by
a square \(h\not\equiv1\bmod q\) permutes them and \(h-1\)
is invertible modulo \(d\). Also \(-1\) is not a square,
so the terms in \(X^{-M/2}+X^{M/2}\) run once through all
primitive \(d\)-th roots. Their sums are \(-1\) for \(q\)
and \(0\) for \(q^2\), by the cyclotomic coefficients.
Thus the lower and upper norms modulo \(4\) are
\(-\lambda^{(q-1)/2}\) and \(\lambda^{q(q-1)/2}\).
The sum of the exponents is even. Therefore
\[
                  C\equiv-1\bmod 4\mathcal O_k. \tag{2}
\]
The norm congruences first hold in the appropriate cyclotomic
integer ring and descend: if an element of \(k\) is in
\(4\mathcal O_{K_d}\) then its quotient by \(4\) is integral
and belongs to \(\mathcal O_k\).

At \(q\), the only coefficient of \(L_nF_n\) not divisible by
\(q\) is the last one, \(L_n/q^2\). Hence \(A(\zeta_d)\) modulo
the unique prime above \(q\) is the same nonzero \(\lambda_q=L_n/q^2\)
in both packets. The total exponent \((q^2-1)/2\) is even.
Consequently \(C\) is a unit at \(q\) with square residue there.
In particular \(g\) is odd and \(q\nmid g\).

## Square resultant forces a specific content character

Suppose \(N(C)=s^2\) with rational \(s\ne0\). Choose its sign
so \(C+s\ne0\). The identity
\[
 (C+s)^2=C\,(\operatorname{Tr}C+2s)
\]
exhibits \(C=t\beta^2\) for a nonzero rational \(t\) and
\(\beta\in k^\times\). Absorbing rational squares, take \(t\)
to be a signed squarefree integer. If it is divisible by \(q\),
absorb the square \((\sqrt{-q})^2=-q\) into \(\beta\).
Thus \(q\nmid t\). Since (2) makes \(C\) a 2-adic unit
and 2 is unramified in \(k\), \(t\) is odd, \(\beta\) is
integral at 2, and \(\beta^2\bmod2=1\). The algebra
\(\mathcal O_k/2\) is reduced, so \(\beta\bmod2=1\) and
\(\beta^2\bmod4=1\). Equation (2) gives \(t\equiv-1\bmod4\).
At \(q\), \(\beta\) is a unit. The square residue of \(C\)
therefore gives \((t/q)=+1\).

For every rational \(p\ne q\), the extension \(k/\mathbb Q\)
is unramified locally at \(p\), so each prime over \(p\)
has valuation of \(C\) congruent to \(v_p(t)\bmod2\).
Since \(g\) is the greatest rational integer dividing \(C\)
in \(\mathcal O_k\), \(v_p(g)\) is the minimum of those
valuations. Its parity is \(v_p(t)\); in particular \(|t|\)
is the squarefree part of \(g\). Multiplying the two
conditions \(t\equiv-1\bmod4\) and \((t/q)=+1\), the sign of
\(t\) cancels because \(q\equiv3\bmod4\).
Quadratic reciprocity gives
\[
 -1=\chi_4(t)(t/q)=\chi_4(g)(g/q)=(q/g),
\]
which proves (1). No rational prime factorization of \(g\)
is needed for its Jacobi symbol.

## Precisely which collision sites can affect (1)?

For an odd \(p\ne q\), view the contact primes in the two
cyclotomic packets above the places of \(k\). Reduction is
étale. For each place \(w\) of \(k\) over \(p\), transitivity
and the local norm formula give
\[
 v_w(C)=
 \sum_{d=q,q^2}\ \sum_{\mathfrak P\mid w}
       f(\mathfrak P/w)\,v_{\mathfrak P}(A(\zeta_d)).
 \tag{3}
\]
Hence if \(p\) splits in \(k\), it divides \(g\) iff there
are contacts on both sides. If \(p\) is inert, it divides
\(g\) iff there is any contact. Such inert contacts occur in
reciprocal geometric pairs because \(-1\) belongs to the
Frobenius subgroup in both cyclic cyclotomic packets.
Thus a prime dividing \(g\) is always a collision prime.

Only \((q/p)=-1\) matters to (1): equivalently
(i) an inert \(p\equiv1\bmod4\), or (ii) a split
\(p\equiv3\bmod4\) with contacts above both embeddings.
If the sum of \(v_p(g)\) over these two sectors is even
(in particular if every splitting collision is confined to
one side and the inert \(1\bmod4\) sector is even), the
square resultant is impossible. This eliminates an entire
pattern of simultaneous locally square collisions, not just
a given individual prime. The square hypothesis also implies
even rational valuation at each \(p\), but that does not
force even content at split places: two odd contributions
can cancel in the rational norm.

The latter obstruction actually occurs. For \(q=7307\),
\(p=102299\), there are exactly two contacts, both in the
lower packet, at \(82597,64415\bmod p\) with depth one.
The square exponent \(1792\bmod q\) sends the first root to
the **inverse** of the second, so the two belong to opposite
embeddings of \(k\). This is a split \(p\equiv3\bmod4\), with
\((q/p)=-1\), and (3) gives \(v_p(g)=1\).
Thus a proof that there are *no* such negative-character
content primes is false for the actual fixed polynomial.
What remains open is the global parity, allowing other
contact primes to contribute. The cyclic word in #804 can
help separate their signs; a new uniform argument is needed.

## Reproduction and checks

Run `python3 Yamamura/Research/check_relative_fiber_collision_obstruction.py`
with python-flint. It computes the exact upper relative norm
and \(C\) at \(q=7\) and \(q=11\), checks the nested norm
against the uncompressed integer resultants, and gives
\(g=1\) at the strict-Q3 \(q=7\). This is an independently
recovered known degree, not new finite coverage. It also
checks the exact contact support and two normalized depths
for \(q=7307\). The synthetic quadratic integer
\(-5(1+4\eta)^2\) for \(q=7\) has square norm, correct special
residues and \(g=5\), so the two residues alone are insufficient.
Lean checks the rational-squareclass identity and integral
basis norm identity; the norm, local support and reciprocity
arguments above are written proofs.

## Real quadratic refinement for \(q\equiv1\bmod4\)

Use \(k=\mathbb Q(\sqrt q)\), with
\(\eta=(-1+\sqrt q)/2\), and define \(C,g\) by the same
nested norms. The norm \(C\) is **totally positive**:
both cyclotomic fields are totally imaginary, so, at
either real embedding of \(k\), each product groups into
conjugate pairs of positive absolute squares.

This time \(-1\) lies in the square subgroup. The dyadic
first correction vanishes in each packet because each
pair of reciprocal roots is counted twice. Therefore
\(C\equiv+1\bmod4\mathcal O_k\). The \(q\)-unit square
residue is unchanged. If \(N(C)\) is square then take
\(C=t\beta^2\) as above, replacing the factor \(q\), if
needed, by the square of \(\sqrt q\). Now \(t>0\) by total
positivity. It follows that \(t\equiv1\bmod4\),
\((t/q)=+1\), and \(t\) is the positive squarefree part
of \(g\). Hence the stronger two necessary conditions
are
\[
                g\equiv1\bmod4,\qquad (g/q)=+1.
\]
Either failure proves nonsquareness. In particular at the
actual strict-Q3 \(n=25\) the checker obtains exact \(g=31\),
so the **real positivity** test excludes a square even
though \((31/5)=+1\). This is an alternate proof at a known
degree, not new degree coverage. Across both kinds of
quadratic subfield the unified necessary Jacobi condition
is \((q/g)=(-1/q)\), with \(g\equiv1\bmod4\) separately
necessary in the real case. The support description (3)
still applies; here the \((q/p)=-1\) sector is precisely
the inert sector.

## Modulo 8: another necessary content bit when 2 splits

The full quadratic norm has a rational residue even modulo 8.
Writing \([P]\) for the indicator of a condition, the uniform
word is
\[
 C\equiv
 \begin{cases}
 1+4[(-3/q)=-1],&q\equiv1\bmod4,\\
 -1+4[(-6/q)=-1],&q\equiv3\bmod4 .
 \end{cases}
 \pmod{8\mathcal O_k}. \tag{4}
\]
In particular when \(2\) splits (respectively \(q\equiv1,7\bmod8\))
one can compare the rational squareclass representative **directly**
with (4) modulo 8. Indeed a unit in either completion
\(\mathbb Q_2\) has square \(1\bmod8\). In the real case
\(t>0\); in the imaginary case the sign of \(t\) is
\((g/q)\), since \((t/q)=+1\) and \((-1/q)=-1\).
Every odd square is \(1\bmod8\), so the necessary conditions are
\[
 \begin{array}{ll}
 q\equiv1\bmod8:& g\equiv 1+4[(-3/q)=-1]\pmod8,\\
 q\equiv7\bmod8:& (g/q)\,g\equiv -1+4[(-3/q)=-1]\pmod8 .
 \end{array}
\]
This strengthens the modulo-4 tests; the Jacobi restrictions
still apply.

For the calculation let \(z=\zeta_d^{M/4}\).
Apart from the factor \(\lambda\zeta_d^M\), the actual
normalized weight mod 8 is \(1+2s+4t_0\), with
\(s=z^{-2}-z^2,\ t_0=z^{-3}+z^{-1}+z\). The scalar exponent
in the total product is even, so the odd factor \(\lambda\)
does not matter mod 8; the monomial powers cancel as above.
Use \(H\) for the square subgroup in each conductor.
In the upper conductor the sum of the roots in either
quadratic half vanishes exactly, since all \(q\) lifts of
every exponent modulo \(q\) occur.

In the real case, pair \(z^a,z^{-a}\) in \(H\).
Their normalized product is
\(1+4(z^{-3a}+z^{3a}+z^{-4a}+z^{4a})\bmod8\).
The correction summed over pairs is the sum of the
periods from multipliers 3 and 4 on \(H\).
Both vanish in the upper conductor. In the lower, if
\((3/q)=+1\) they are the same period, and if it is \(-1\)
they sum to \(-1\). This gives the first line.

In the imaginary case let \(\eta'\) be the lower period
formed with \(z^{2a}\) for \(a\in H\). Then the sum
of the \(s\)'s is \(-1-2\eta'\), of square \(-q\).
Also \(\sum s^2=-1-2(q-1)/2=-q\), so the cross sum
\(\sum_{a<b}s_as_b\) is exactly zero. The sum of the
\(t_0\)'s is the lower period formed with multiplier
\(-3\) on \(z^a\), minus one. In the upper packet the
three sums are respectively 0 for \(s\), \(-q(q-1)\)
for \(s^2\), and 0 for \(t_0\); its normalization is
therefore \(1+4\bmod8\).
Combining both packets, the residue is \(-1\) plus four
times the difference of the lower period from multiplier
\(-3\) and \(\eta'\). They are equal or conjugate according
to \((-3/2\,/q)=(-6/q)\). Conjugate periods differ by
\(1\bmod2\), giving the second line.

The checker recomputes (4) independently via modular
polynomial multiplication for nine actual strict-Q3
prime squares. The Lean addition checks reciprocal-pair
multiplication in characteristic dividing 8. The period
sums and the uniform word are written arguments.

**Strict gain at the known degree \(41^2\).** The independent
exact nested norm computation gives \(g=1\), so both
the modulo-4 content condition and the earlier Jacobi
condition pass. But \(q=41\equiv1\bmod8\), and the direct
modular norm confirms \(C\equiv5\bmod8\). Since 2 splits
in \(\mathbb Q(\sqrt{41})\), a square rational norm would
require \(C/g\) to be a square of a unit at both dyadic
places, impossible at residue 5. The rational norm alone
has square class \(5^2\equiv1\bmod8\) at 2. This supplies
a different certificate for an already-known degree,
not new degree coverage. The optional uncompressed
integer resultant cross-check inside the checker is
omitted only at 41; the two nested norm products and
coefficient content there are exact over the integers.
