# Hidden dyadic marks in real 2-power cyclotomic subfields

Parent #1 (exploration/target). Compare #474 (quadratic real mark),
#659/#661 (imaginary quadratic marks), #683 (tame support).
This note gives a pointwise constraint on the actual prime support
even when **every lower real projection is dyadically silent**.

## Exact dyadic word, including nonsplit 2

Let \(q>3\) be prime, \(r\ge1\), \(2^{r+1}\mid q-1\), and
\(n=q^{2a}\) (\(a\ge1\)) in strict dyadic Q3. Put
\(K_j=\mathbb Q(\zeta_{q^j})\), and let \(E_r\) be the unique real
subfield of \(K_1\) of degree \(2^r\). Write
\[
 A=L_n F_n,\quad L_n=\operatorname{lcm}(1,\ldots,n),\quad
 T_r=\prod_{j=1}^{2a} N_{K_j/E_r}(A(\zeta_{q^j})).
\]
The field is totally real because the relative subgroup contains
inversion. All factors are nonzero: on \(z^n=1,\ z\ne1\), the imaginary
part of \(F_n(z)\) is
\(\operatorname{Im}(z)\int_0^1 (1-t^n)/|1-tz|^2\,dt\), nonzero at
nonidentity odd torsion. Hence \(T_r\) is totally positive.
Its rational norm equals \(\operatorname{Res}(S_n,A)\) with
\(S_n=(X^n-1)/(X-1)=F_n'\). The rational discriminant has this same
squareclass: the remaining factor is \(n/L_n^{n-1}\), a square
with positive sign in odd square degree.

Take \(K=\lfloor\log_2 n\rfloor\), \(x=\zeta_{q^j}^{2^{K-2}}\).
Modulo 8 the normalized input \(2^K F_n\) is
\[
 4x+2x^2+4x^3+x^4+4x^5+6x^6
 =x^4[1+2(x^{-2}-x^2)+4(x^{-3}+x^{-1}+x)].
\]
All other terms have numerator valuation at least three. The scalar
\(L_n/2^K\) is odd and its exponent in every relative norm is even,
so it does not affect the word. For an inverse pair the product is
\[
 1+4(x^3+x^{-3}+x^4+x^{-4})\pmod 8.
\]
Multiplying all inverse pairs gives the half-subgroup trace sum
of \(x^3\) and \(x^4\). At every \(j\ge2\) the subgroup contains the
full reduction kernel at the last layer, whose geometric sum on
each of these two unit exponents is zero. Only \(j=1\) remains.

Write \(G=\mathrm{Gal}(E_r/\mathbb Q)\simeq C_{2^r}\) additively and
\(D=\langle[2]\rangle\subseteq G\); the dyadic places are indexed by
\(G/D\), after a common choice of orientation. At a fixed residue
embedding of \(\mathbb Q(\zeta_q)\), let \(a_i\in\mathbb F_2\)
be the sum of the primitive roots in the preimage of coset \(i\).
It lies in \(\mathbb F_2\) by Frobenius invariance and
\(\sum_i a_i=1\) (the sum of nonidentity \(q\)-th roots is \(-1\)).
At each dyadic place the element is \(1+4w_i\), and its unramified
quadratic class is exactly
\[
 \delta_i=\operatorname{Tr}_{k_i/\mathbb F_2}(w_i)
         =a_i+a_{i+[3]},\qquad i\in G/D .
\]
Indeed \(4\) and the normalization exponent \(2^{K-2}\) act within
\(D\). The unramified local square criterion follows by writing a
square root as \(1+2z\); one needs \(z^2+z=w_i\), an
Artin--Schreier equation with unit derivative. Thus \(T_r\) is
dyadically nonsquare somewhere if and only if \([3]\ne0\) in \(G/D\).
For the reverse implication, a nonzero shift has even-length
cycles; if all differences vanish, \(a_i\) is constant on each
such cycle and its total sum is zero, a contradiction.

## Odd-valuation and local-symbol consequences at the same degree

The narrow class number of \(E_r\) is odd. Otherwise the maximal
2-primary narrow class field extension \(M/E_r\) is nontrivial
and stable under \(\mathrm{Gal}(E_r/\mathbb Q)\). The group
\(\mathrm{Gal}(M/\mathbb Q)\) is a 2-group and its only finite
inertia is at \(q\), of order \(2^r\) (the relative extension
is unramified at all finite primes). Its normal closure is the
whole group, because the fixed field of that normal closure
would be unramified at all finite primes over \(\mathbb Q\),
impossible by Minkowski except for \(\mathbb Q\). A proper
subgroup of a finite 2-group lies in a normal maximal subgroup
of index two. Thus inertia cannot be proper, contradicting
nontriviality of \(M/E_r\). See Stevenhagen,
[Redei reciprocity, governing fields and negative Pell](https://doi.org/10.1017/S0305004121000335)
for the narrow class-field convention. This argument allows
ramification at real places in the narrow extension.

Let \(h^+\) be the odd narrow class number and choose totally
positive \(\pi_i\) generating the \(h^+\)-th power of the \(i\)-th
dyadic prime. Hilbert reciprocity applied to \((T_r,\pi_i)\)
gives the simultaneous parity equations
\[
 \prod_{\mathfrak p\nmid 2}
       \left(\frac{\pi_i}{\mathfrak p}\right)^{v_{\mathfrak p}(T_r)}
       =(-1)^{\delta_i}.
\]
Here the parentheses on the left are the quadratic characters in the
odd residue fields. At the other dyadic places \(\pi_i\) is a unit,
and the unramified squareclass gives symbol 1; at the selected
dyadic place its valuation is odd. The real symbols are 1.
At every odd prime \(\pi_i\) is a unit, giving precisely the written
residue factors. Consequently each active dyadic row forces at
least one marked odd prime ideal valuation in the actual \(T_r\).

At \(q\), \(q^{2a} F_n(\zeta_{q^j})\equiv1\) at the ramified place,
so \(q\) cannot carry that odd valuation. If a tame rational prime
\(p\) has even order modulo \(q\), each relative residue degree
in \(K_j/E_r\) is even: complex conjugation is an element of
the even Frobenius subgroup and fixes \(E_r\). Thus every
\(T_r\)-valuation above \(p\) is even. All marked odd valuations
therefore occur at primes of **odd order modulo \(q\)** and, in
particular, split completely in \(E_r\). This restriction concerns
actual valuations, not just hypothetical primes. It is not yet a
rational witness: even under the square hypothesis a prime can carry
an even number of odd labels in the \(2^r\) places.

## First marks at any real layer, in every large Q3 block

Suppose \(2\) is a \(2^r\)-th power modulo \(q\), and the image of
\(3\) in \(G\) is the unique order-two element. Then 2 splits
completely and \(\delta_i=\delta_{i+2^{r-1}}\). An odd number of
these pairs are active (sum the bits in one representative of
each pair). Every lower projection is dyadically silent, since the
shift of 3 projects to zero in each proper quotient, or equivalently
the two identical bits sum to zero on norm descent.

For every fixed \(r\ge2\) these hypotheses hold for a positive
density of primes. Over
\(B=\mathbb Q(\zeta_{2^{r+1}},2^{1/2^r})\), unramified at 3,
\(X^{2^r}-3\) is Eisenstein at any prime above 3.
Adjoining a root gives a cyclic degree-\(2^r\) extension of \(B\),
normal over \(\mathbb Q\). The unique order-two member of the
relative group (sending the chosen root to its negative) is
central in the full group. Chebotarev for this singleton
forces \(q\) to split in \(B\) and
\(3^{(q-1)/2^r}=-1\bmod q\). In particular, the prime-root
interval of every sufficiently large strict-Q3 block, whose
endpoint ratio is the fixed number \(\sqrt{7/6}>1\), contains
such primes. This is a density theorem for the stronger projected
mark, not a density or universal claim for rational nonsquareness.

## Actual controls and verification

At \(q=337,1777\) the first mark is quartic, despite silence in
the quadratic projection. At \(q=2593\) the first mark is octic,
despite silence in both quadratic and quartic projections. All
three squares are actually strict-Q3. Independent literal
prime-conductor products and block reductions check the normalized
mod-8 word, and an \(\mathbb F_2\) factor computation checks the
dyadic-place bits. The upper-conductor literal calculations for
\(q=17,41,73,337\) check its word is 1; non-Q3 inputs are explicitly
six-slot controls.

At \(q=1777\) and \(q=2593\), exact enumeration of all
14,338 and 14,286 primes at most \(q^2\) of odd order modulo \(q\)
finds no nonidentity stationary root in either of the actual
conductors: test the leading harmonic polynomial against \(X^{q^2}-1\)
at each prime using its largest \(p^a\). Consequently the odd
quartic and octic valuations from the new marks necessarily occur
**above the degree** in these two cases. At \(q=337\) the one
below-degree odd-order support \(p=6067\) is correctly retained.
No above-degree prime is identified, and no rational odd
valuation is inferred from the quartic or octic certificate alone.

    python3 Yamamura/Research/check_dyadic_subfield_marks.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean checks the inverse-pair expansion mod 8, the addition of
dyadic words, the first-visible transfer parity, and actual
quartic/octic arithmetic. The cyclotomic, class-field and
Chebotarev links are written mathematics.

**First remaining obligation:** rule out the even-label pairing of
these higher marked valuations at every prescribed degree, or
derive a distinct nonsquare local unit. The higher row contains
information erased by all lower quadratic tests but need not
survive the full rational norm.
