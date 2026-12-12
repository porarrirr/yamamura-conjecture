# Exclude nonsplit cross-conductor cancellation using the constant harmonic row

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7642738459)), #683, #703, #710, #711. Exploration, fixed constant one.

## A compact certificate for a full relative fibre

Let \(\ell e\mid n\), where \(\ell\) is prime and \(\ell\mid e\).
At a prime \(p\nmid n\) write \(f_j=\operatorname{ord}_j(p)\).
Suppose \(f_{\ell e}/f_e=\ell\): the upper roots are genuinely
nonsplit over the lower residue field. For primitive upper root
\(z\), put \(y=z^\ell\). Every root of \(X^\ell-y\) has order
\(\ell e\) because \(\ell\mid e\). The finite-field degree formula
therefore makes \(X^\ell-y\) the minimal polynomial of \(z\)
over \(\mathbb F_p(y)\).

Let \(L_j=\operatorname{lcm}(1,\ldots,j)\), \(A=L_n F_n\),
and \(m=n/\ell\). Group \(A(z)\) by powers \(z^0,\ldots,z^{\ell-1}\),
with coefficients in the lower residue field. If \(A(z)=0\),
every row vanishes by the relative degree. The constant row is
\[
 \frac{L_n}{\ell L_m}\,B_{\ell,n}(y),\qquad
 B_{\ell,n}(Y)=\ell L_m+\sum_{j=1}^m (L_m/j)Y^j .
\]
Indeed the constant term is \(L_n\) and the other entries have
original exponents \(\ell j\). The prefactor is integral by
the definition of an lcm. For \(p>n\) it is a unit, and more
generally it suffices that \(p\nmid L_n/(\ell L_m)\).
Consequently \(p\) divides
\(R_{\ell,e}=\operatorname{Res}(\Phi_e,B_{\ell,n})\).
For any known competing conductor norm \(W\), one gcd
\(\gcd(W,R_{\ell,e})\) screens all possible simultaneous
contacts in this relative nonsplit sector. The claim is only
a necessary condition on a full fibre: a lower row root
need not extend, and a relatively split upper contact need not
zero the row. No root coordinate modulo \(W\) or full norm
in conductor \(\ell e\) is required.

## Prime squares: a relative-splitting restriction at every prime

Put \(n=q^2\) and \(\ell=e=q\). At \(p\le n\), \(p\ne q\),
the normalized leading harmonic polynomial is \(H_b(X)^{p^a}\)
up to a scalar, with \(p^a\) the largest power at most \(n\),
\(b=\lfloor n/p^a\rfloor<q\). Indeed if \(p<q\) then \(b<p\)
and if \(p>q\) then \(b\le n/p<q\). Thus no primitive
\(q^2\)-root of relative degree \(q\) can be a contact there.
At \(q\) the leading term is a monomial. This covers the
range where the compact row prefactor might not be a unit.

For the actual strict-Q3 primes \(q=5,7,29,41,59,83\),
the exact compact gcds with \(W_q\) are respectively
\(1,1,1,83,1,167\). In particular **every** cross-conductor
collision at these six prime squares must have trivial upper
relative Frobenius, with no height cutoff. If it splits
completely downstairs, it must split completely upstairs.
The two nonunit-prefactor controls, \(q^2,p=(41^2,83),(83^2,167)\),
really do have one lower contact and no upper contact. Their
full critical gcds are \(X+13\) and \(X+20\), and the
normalized divided digits 15 and 55 verify odd rational
discriminant valuation independently.

## Apply to the further conductor-79 witness at 237²

At \(n=237^2=56169\), use the actual \(W_{79}\) from #711,
a positive integer of 6,318,863 bits. The three screens
\[
 (\ell,e)=(79,79),(79,237),(79,711)
\]
all give gcd 1. Their row resultants have 80,627,
161,254 and 483,761 bits; the largest base degree is 468.
Hence for any \(p>n\) splitting in conductor 79, with
\(p\not\equiv1\bmod79^2\), **none** of the upper conductors
\(6241,18723,56169\) can cancel a conductor-79 valuation.
Indeed all the lower bases contain \(79\) only to exponent
one and their other residue degrees divide 6, prime to 79;
so the relative degrees are all 79 at such a \(p\).

The fourth exact screen \((\ell,e)=(3,237)\) also has gcd 1
(row norm 4,215,960 bits). On a prime splitting in conductor
79, the relative extension from 237 to 711 has residue
degree 3 precisely when \(p\not\equiv\pm1\bmod9\).
This eliminates conductor 711 in that sector.
Together with #711's exact exclusions of conductors 3, 9,
and 237, any further odd \(W_{79}\) witness guaranteed by
#711 above \(10^{11}\) is an odd **full-discriminant**
witness if it lies outside
\[
      \{p\equiv1\bmod79^2\}\ \cup\ \{p\equiv\pm1\bmod9\}.
\]
This is an exhaustive congruence restriction on where
cancellation could still occur, not a proof that an
unidentified further witness escapes this union.

Verification: Python 3.12.16/FLINT 0.9/SymPy 1.14;
\`python3 Yamamura/Research/check_full_fibre_row_cross_screen.py\`
checks the six prime-square audits and local controls, and
\`--anchor\` replays all four 237² exclusions. The benchmark
took 52.646 seconds for the lower norm, about 11 seconds for
the first three compact screens, and 72.737 seconds for the
fourth. No large upper norm or factorization was used.
Lean checks the short-basis and constant-row implications
from the minimal polynomial degree. The Frobenius and
resultant links are written. Open: relatively split overlaps,
and selecting a noncancelling witness for every prescribed
strict-Q3 prime square.
