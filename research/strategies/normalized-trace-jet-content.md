# Separate reciprocal diagonal content from opposite-label overlaps

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7563807472)),
#24/#171/#210/#363/#476. Mathematical research, exploration. The
original trace-norm identity and gap-restricted reciprocal exclusions
are prior work. The new part is the normalized derivative at all
odd unramified primes and its exact content decomposition.

## 1. An integral derivative jet of half degree

For odd \(n>1\), put \(m=(n+1)/2,\ A=LF_n\) with the actual
harmonic coefficients, \(B=X^{2m}A(X^{-1})\), \(Y=X+X^{-1}\)
and \(U=X-X^{-1}\). Define \(P\in\mathbb Z[Y]\) by \(A+B=X^mP(Y)\)
and \(D\in\mathbb Z[Y]\) by \(B-A=X^mU D(Y)\). These polynomials
are integral: \(X^k+X^{-k}\) and \((X^k-X^{-k})/U\) are the usual
integral Chebyshev recurrences in \(Y\), so summing the pairs of
coefficients of \(A\) gives these definitions with no denominators.
Since \(A'=L\Psi_n,\ \Psi_n=1+\cdots+X^{n-1}\) is reciprocal,
\(X(A+B)'=2m B\) and consequently **\(P'=mD\)** over \(\mathbb Z\).
Use the integral polynomial \(D\), not the reduction of \(P'\)
divided by \(m\), which would fail when the residue characteristic
divides \(m\).

At a nonidentity \(n\)-th root \(x\) in a local field above
\(p\nmid2n\), \(U(x)\) is a unit: the order of an odd root of
unity prime to \(p\) is preserved upon reduction, so \(x^2\not\equiv1\).
Hence the linear map recovering \(2X^{-m}A=P-U D\) and
\(2X^{-m}B=P+U D\) gives the exact equality at every precision
\[
 \min\{v(A(x)),v(A(x^{-1}))\}=\min\{v(P(Y)),v(D(Y))\}.
\]
Write \(\Psi_n=X^{m-1}Q(Y)\), \(\deg Q=m-1\). Applying the
Euler derivative twice gives the exact identity
\[
 (Y^2-4)D'(Y)+YD(Y)-mP(Y)=-2LQ(Y).
\]
Thus at \(Q(Y)=0\) the additional derivative \(D'(Y)\) is in
the same local ideal. For \(p>n\), a reciprocal critical pair
occurs iff the \(Y\)-coordinate is a triple root of \(P\bmod p\)
and lies on \(Q=0\). The multiplicity is exactly three:
differentiating the displayed identity gives
\((Y^2-4)D''=-2LQ'\) at the common root, nonzero because
\(\Psi_n\bmod p\) is separable and \(Y=X+X^{-1}\) merges only
the inversion pairs. At \(p\mid m\) use the normalized jet
\((P,D)\), not the usual derivative criterion.

There is a related exact check on the actual paired norm
polynomial \(S=P^2-(Y^2-4)D^2\): the two differential
identities cancel the cross terms and give
\[
             S'=4L D Q .
\]
Here \(S(X+X^{-1})=4A(X)A(X^{-1})\).
At \(p>n\), in a trace root of \(Q\), a root of just one of the
reciprocal factors gives a double root of \(S\) (since \(D\)
is nonzero); roots of both factors give a **quadruple**
root of \(S\) (since \(D\) has order exactly two, as proved
above). The control \(n=21,p=41\) checks that the same trace
root is triple in \(P\) and exactly quadruple in \(S\).

## 2. Exact diagonal and residual parts of actual imaginary content

Take Q3 \(n=q^{2h}\) with prime \(q\equiv3\bmod4\), \(E=\mathbb Q(\sqrt{-q})\).
Use the actual content \(g=\gcd(a,b)\) of \(T=a+b(1+\sqrt{-q})/2\)
from #476. The root-of-unity twists there do not affect any
place valuation. For \(d=q^j\), put \(K_d^+=\mathbb Q(\zeta_d+\zeta_d^{-1})\)
and \(y_d=\zeta_d+\zeta_d^{-1}\). Define the positive integer
\[
 J=\left(\prod_{j=1}^{2h}
    N_{K_{q^j}^+/\mathbb Q}
       \big((P(y_{q^j}),D(y_{q^j}))\big)\right)_{(2q)'},
\]
where parentheses denote the ideal sum and the subscript
removes powers of \(2,q\). This is a half-degree ideal norm
index, with no need to separate two nearly equal enormous
relative norm coefficients. It is also computable without
integer prime factorization: take the gcd in the coefficients
of \(\operatorname{Res}_Y(\Phi_d^+,P+tD)\) for each conductor
and strip \(2,q\). Indeed over a splitting completion the
resultant is the product of the linear pencils at the
embeddings; the valuation of the coefficient content of each
pencil is the minimum of its two coefficients' valuations, and
the Gauss valuation is multiplicative. This gives the same
ideal norm, with residue degree multiplicities.

For \(p\ne2,q\) inert in \(E\), the Frobenius order \(f\) in
\(K_{q^j}\) is even and its unique order-two element is complex
conjugation. Both \(K_{q^j}/E\) relative residue degree and
\(K_{q^j}^+/\mathbb Q\) residue degree therefore equal \(f/2\).
Above each real trace prime there is precisely one complex
prime. Its two inverse values have the same depth. The jet
identity shows
\[
                        v_p(J)=v_p(g) \quad (p\text{ inert}).
\]

For \(p\) split in \(E\), the Frobenius order \(f\) is odd.
Above each real trace prime there are precisely two primes,
one over each of the two \(E\)-labels; give their actual
depths \(a_w,b_w\) in that fixed label order. Here \(w\)
ranges over real trace primes in all the conductors and
\(f_w\) is the respective residue degree. Then
\[
 \begin{split}
 v_p(J)&=\sum_w f_w\min(a_w,b_w),\\
 v_p(g/J)&=\min\left(\sum_w f_w(a_w-b_w)_+,
                      \sum_w f_w(b_w-a_w)_+\right).
 \end{split}
\]
The second equality subtracts the diagonal min from each
whole label sum. In particular \(J\mid g\);
\(g/J\) is supported only at split primes with **both**
orientations present at different real trace primes (in
either the same or different conductors). The diagonal part
can include substantial inert support and is not to be
counted as an odd rational valuation witness.

## 3. Checks and first unresolved obligation

The exact modular replay compares the half-degree jets with
the original reciprocal polynomials, including actual
\(n=29,p=3\) and \(n=39,p=5\) where \(P'\) vanishes modulo
\(p\) but \(D\) is nonzero. The actual reciprocal collision
\(n=21,p=41\) is a triple root of the trace polynomial. At
the composite Q3 check \(n=117^2\), \(p=11\) is inert in
\(\mathbb Q(\sqrt{-3})\); the two-layer \(3,9\) harmonic
block has trace depths 1 and 0 and therefore diagonal
content valuation 1, matching the actual \(11\)-part in
#476. For that check we use only the stated \(3,9\) block,
not the whole discriminant.

Run `python3 Yamamura/Research/check_normalized_trace_jet_content.py`
(python-flint 0.9.0) and `python3 scripts/verify.py`. Lean checks
the elementary pair inversion and min identities, not the
cyclotomic ideal norms or the full differential derivation.

For a square in the prime-power Q3 family, #476 now takes
the form \((q/J)(q/(g/J))=-1\). The remaining arithmetic
work is to control the exact sign of the normalized jet
index and exclude off-diagonal opposite-label support
of negative sign, or find another rational witness.
No such uniform exclusion or complete proof is claimed.

## Lean verification status

`Yamamura.Research.NormalizedTraceJetContent` compiles under Lean 4.36 and is kernel-checked: reciprocal recovery `(a+b∓(b−a)) = (2a,2b)`, min-pair removal `(min+(a−b), min+(b−a)) = (a,b)` — the exact min-of-two-sums residual identity, diagonal shift invariance, and the paired energy-derivative identity reducing `2pp′−2yd²−2(y²−4)dd′` to `4ldq` via the normalized derivative. Registered as graph node `normalized-trace-jet-input`. Number-field proofs remain unformalized.
