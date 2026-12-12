# Recover the conductor-79 companion and audit the full determinant

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7642437293)), #697, #699, #707, #709. Actual constant one; exploratory, no route switch.

## Explicit companion with no cross-conductor cancellation

At the strict-Q3 degree \(n=237^2=56169\), #707 forced a
conductor-79 split prime above \(10^7\) with odd ideal depth.
A recovered companion is **\(p=1324158817\)**. The full critical
gcd (not just the gcd at conductor 79) is
\[
 \gcd_{\mathbf F_p[X]}(F_n,(X^n-1)/(X-1))=X-216181932 .
\]
Its only root has order 79; the lift of that root with \(y^n=1\bmod
p^2\) is \(y=1630509226772812793\bmod p^2\). Direct modular
evaluation gives \(F_n(y)/p=408145211\bmod p\). Thus the positive
depth is exactly one. The gcd checks **all** conjugates and all
conductors, including geometrically nonsplit factors, at once.
Indeed \(p>n\), so the coefficients are integral at \(p\); the
critical polynomial is separable modulo \(p\) and splits in an
unramified extension. All critical values other than the displayed
one are units, and the displayed root lifts in \(\mathbf Q_p\).
The valuation of the full critical resultant and of the rational
discriminant is therefore one, since the discriminant differs by a
factor \(n\) and a sign (and \(p\nmid n\)).

The root lift is tested independently of the polynomial gcd. The
checker constructs \(F_n\bmod p\) using the modular inverse
recurrence; it evaluates the rational series directly modulo
\(p^2\) with inverse denominators. Prime certification is exhaustive
trial division by primes through \(\sqrt p\). This witness is
independent of the two conductor-711 primes exhibited in #709.

## The word is not exhausted by the recovered witness

Let \(K=\mathbf Q(\zeta_{79})\), \(G=(\mathbf Z/79)^\times\),
\(A=L_n F_n\) and \(W_{79}=\operatorname{Norm}_K A(\zeta_{79})\).
Apply the split projector of #707 to the self Hilbert word of this
critical value. For \(G\cong C_{78}\) it is
\[
 (1+[-1])(1+[23])(1+[8]),
\]
where the two odd shifts have orders 3 and 13. Nontrivial
Frobenius implies invariance under at least one corresponding
prime-order subgroup, so every unramified nonsplit word is killed.
The only ramified prime in \(K\) is 79, where the actual value is
a unit: the leading harmonic digit at tame identity is \(H_9(1)=47
\bmod79\). Q3 guarantees the total dyadic word is zero, by the
inverse-pair trace cancellation in #707. The complex contribution
is trivial. Hence the sum of the projected split words is zero.

If a split place has exactly one odd depth, at root \(z\), the
word at \(j\) is \([j=1]\chi_p(-1)+u_j+u_{j^{-1}}\), where
\(u_j\) is the quadratic character bit of the divided unit at
\(z^j\). Multiplying every value by the same local unit has no
effect on the self pairing. At 1423, the conductor-79 word uses
\(z=1054\) and divided unit 243 for \(1423 F_n\).
For the ordered eight shifts \((1,78,23,56,8,71,26,53)\),
the bits at translate 5 are
\[
 \begin{array}{c|c|c}
 p&\text{unprojected bits at the eight shifted indices}&\text{sum mod 2}\\
 1423 &(1,0,1,1,0,1,1,0)&1\\
 1324158817 &(0,0,0,1,1,1,0,1)&0 .
 \end{array}
\]
Here the residue polynomial at 1423 is \(H_{39}\) composed with
Frobenius (which is the identity on the split field), and the
companion uses the full \(F_n\). The residual is nonzero.

The only split contact at most \(n\) is the anchor 1423 (80 primes
checked). For larger split primes the exact integer norm has
6,318,863 bits. Segmented progression sieving and product-tree
gcds show the recovered prime is the only contact among the
52,791,745 split primes from \(n+1\) through \(10^{11}\). Thus
**another prime \(>10^{11}\)** splits at 79 and has odd ideal
depth. This proves existence without identifying the prime.

## A complete lower-layer collision cut and independent proof

Let \(D_{79}(T)=\operatorname{Res}(\Phi_{79},A+T)\), and let
\(J_{79}=D_{79}'(0)\). The exact values satisfy
\(\gcd(W_{79},J_{79})=1\). At any unramified prime two or more
geometric zeros make \(T^2\) divide the reduced pencil, hence
make both constant and linear terms vanish. Thus every prime
dividing \(W_{79}\) has exactly one geometric contact in this
layer. The root is fixed by Frobenius; its order 79 forces the
prime to split at 79. The argument covers every prime, because
the ramified prime 79 is a unit as shown above.

For the exact calculation, invert \(A\) modulo powers of 2 in
the degree-79 cyclic algebra, starting with \(X^{-M}\) for
\(M=2^{\lfloor\log_2 n\rfloor}\). Newton iteration \(B\gets
B+B(1-AB)\) doubles precision. The trace of \(B\) on the
primitive roots is \(79b_0-B(1)\), so
\(J_{79}=W_{79}\operatorname{Tr}(A^{-1})\) is recovered uniquely
in the centered interval of radius
\(78[L_n(1+\operatorname{bitlength}(n))]^{77}\).
The bound follows by differentiating the product and using the
harmonic height bound \(1+\sum_{j=1}^n 1/j\le
1+\operatorname{bitlength}(n)\).

Independently of the Hilbert-symbol argument, the exact positive
integer \(W_{79}/(1423\cdot1324158817)\) is coprime to the two
removed primes and is not an integer square. Since every
rational prime divisor splits at 79, the same interval screen
forces a prime \(>10^{11}\) of odd **rational valuation of
\(W_{79}\)**. The exact gcds of \(W_{79}\) with the conductor-3,
conductor-9 and conductor-237 norms are all 1. Thus cancellation of this further
witness, if any, is confined to conductors
\(711,6241,18723,56169\) before the additional cuts below. Odd valuation of the full
discriminant is proved only for the explicitly recovered prime.

## Verification and next obligation

    python3 Yamamura/Research/check_forced_companion_isolation.py
    python3 Yamamura/Research/check_forced_companion_isolation.py --screen --collision
    python3 -m unittest discover -s tests
    python3 scripts/verify.py --report /tmp/yam-forced-companion-imports.json

Python 3.12.16, python-flint 0.9.0, SymPy 1.14.0. The default
replay includes the exact witness, both angular rows and the
below-degree screen. The additional slower degree-156 check is available as
`--cross-237`. The full progression screen with the precomputed norm took 312.39 s
and peak 111,560 KiB in the research environment; the cyclic trace and
root-coordinate checks with the precomputed norm took 108.52 s
and peak 1,564,104 KiB. The optional norm screen is exhaustive in
its stated interval, not probabilistic or a factorization.
Lean 4.36 kernel-replays the depth-one arithmetic bridge, the
odd-layer parity rule when all remaining layers are even,
the cofactor identity underlying the root coordinate, and the residual
projected bits. The cyclotomic and \(p\)-adic
arguments above are written proofs; the large arithmetic is
checked separately by Python.

The recovered companion answers the open isolation question from
#707 for this example. The further companion is not yet
isolated in the full critical algebra. The central unresolved
goal is still to force a nonzero **actual** projected row or
another trigger, and to exclude parity cancellation, at every
prescribed strict-Q3 odd square.

The collision replay also computes
\(J_X=W_{79}\operatorname{Tr}(X/A)\) by the same inverse lift
(one shifted coefficient read instead of the constant read).
Since \(J_{79}\) is a unit modulo \(W_{79}\),
\(R=J_X/J_{79}\bmod W_{79}\) is a canonical root coordinate.
At each \(p^e\Vert W_{79}\), the single positive-depth summand
in the trace formula determines \(J_X/J_{79}\), so \(R\)
reduces to the unique contact and satisfies \(\Phi_{79}(R)=0
\bmod p^e\). The replay verifies both \(R^{79}=1\) and \(A(R)=0\) modulo the full norm,
and checks the two known root residues. The 78 values \(R^a\) therefore split
\(\Phi_{79}\) into pairwise comaximal linear factors over
\(\mathbf Z/W_{79}\). This makes it possible to screen
higher conductors in small blocks over the *known* modulus
\(W_{79}/(1423\cdot1324158817)\), without constructing the full
large norms; for example at 6241 use the blocks
\(X^{79}-R^a\). The tests below use this verified root splitting. A nonunit
pivot in future modular Euclidean work should be retained as a
candidate gcd, not interpreted as a collision until a modular
root test confirms it.

## Root-coordinate cuts for the remaining companion

Put \(U=W_{79}/(1423\cdot1324158817)\). Work modulo the full
\(W_{79}\), where the arithmetic context is inexpensive to
initialize because a small factor is known, and take the final
gcd modulo \(U\). For conductor 711, write a primitive root as
\(\xi T\) with \(\xi\) of order 79 and \(T\) of order 9.
Fold \(A(\xi T)\) in the \(T\)-exponent modulo 9, set
\(T^3=\omega\), and write it as \(a+bT+cT^2\) with coefficients
in the \(\omega\)-algebra. Its norm to that algebra is
\(a^3+b^3\omega+c^3\omega^2-3abc\omega\). Next take the
quadratic norm \(u^2-uv+v^2\) of \(u+v\omega\) to obtain
\(B(\xi)\) in the cyclotomic 79-algebra. The absolute
conductor-711 norm is \(\prod_{i=1}^{78}B(R^i)\) modulo \(U\).
Its gcd with \(U\) is **1**, which removes this entire
conductor for the further companion.

For conductor 6241, restrict to \(p\equiv1\bmod79\) but
\(p\not\equiv1\bmod6241\). If \(z\) is a primitive 6241st
root and \(y=z^{79}\), its \(\mathbf F_p\)-conjugates form
the irreducible binomial \(X^{79}-y\). A contact forces
every coefficient of the remainder of \(A\) modulo this
binomial to vanish. The linear coefficient is
\[
 B_1(y)=\sum_{\substack{1\le j\le n\\j\equiv1\ (79)}}
            (L_n/j)y^{(j-1)/79}.
\]
Fold its powers modulo 79. The computed gcd of
\(\prod_{i=1}^{78}B_1(R^i)\) with \(U\) is **1**.
This removes the nonsplit case only, not primes
\(p\equiv1\bmod6241\).

The same cut extends to order \(6241t\) for \(t=3,9\).
Write the root as \(\xi T\) of orders 6241 and \(t\).
The order of Frobenius on \(T\) divides 6, whereas its
order on the lift \(\xi\) is 79. A power of Frobenius
therefore traverses every root of \(X^{79}-y\), with
\(y=\xi^{79}\) and \(T\) held fixed. The linear
coefficient is now \(B_1(y,T)\), obtained by multiplying
each summand above by \(T^j\). Take its norm first
in the tame order-3 or order-9 factor and then multiply
the resulting polynomial over \(R^i\). This tests the
complete nonsplit high-layer support for that coefficient.
Both gcds (for 18723 and 56169) are also 1. Consequently,
**every** prime divisor of the residual conductor-79 norm
not split at 6241 is isolated from all other conductors.
If one such prime has odd valuation, it is a full
discriminant witness. The residual nonsquare proof does
not yet force an odd exponent at a prime of this type.
All possible cancellation of the unidentified witness is
now confined to primes split at 6241 and to the three
conductors 6241, 18723 and 56169.

Both products are evaluated by one cyclic convolution per
polynomial, using \(ij=(i^2+j^2-(i-j)^2)/2\bmod79\).
Multiply coefficient \(j\) by \(R^{j^2/2}\), convolve with
\(R^{-k^2/2}\), then multiply output \(i\) by \(R^{i^2/2}\).
This identity is valid over the composite modulus without
any field inversions. The conductor-711 gcd was independently
replayed using monic-tree multipoint evaluation. Use
`--cross-higher` for the chirp-convolution replay (348.52 s and peak 2,673,588 KiB
with the exact norm and root coordinate already computed).

For primes fully split at 6241 the linear-coefficient
argument does not suffice. A possible direct continuation
at order \(79^2\) is to work in \(X^{79}=y\) and compute
the product of all translates \(A(R^j X)\).
Writing \(P_t(X)=\prod_{j=0}^{t-1}A(R^j X)\), the identity
\(P_{2t}(X)=P_t(X)P_t(R^tX)\) permits binary doubling rather
than 79 independent multiplications. The final product is
constant in \(X\) and gives the relative norm at \(y\).
This still needs a scalable implementation across all 78
lower roots and extensions by the tame factors 3 and 9.
