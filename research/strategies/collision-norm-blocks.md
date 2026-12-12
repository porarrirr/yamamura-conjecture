# Separate mixed collision equations by the relative cyclotomic norm

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7641666005)), #695, #701, #706, #707. Exploration; no endpoint or route change.

## Exact splitting of the equations

Use \(n=q^2\), \(A=L_nF_n\), \(K=\mathbb Q(\zeta_q)\),
\(E=\mathbb Q(\zeta_{q^2})\). Write \(a=A(\zeta_q)\),
\(b=A(\zeta_{q^2})\), \(B=N_{E/K}(b)\), and \(H=\mathrm{Gal}(E/K)\).
For either field write \(C_p(v,w)\in\mathbb F_2\) for the sum,
over its places above a rational odd prime \(p\), of the Hilbert
symbol exponents. For \(p\ne q\), the following exact identities hold,
using \(\bar j\) for restriction to \(K\):
\[
\begin{split}
 C_p^{E}(a,b^j)&= C_p^{K}(a,B^{\bar j}),\\
 \sum_{h\in H}C_p^{E}(b,b^{jh})&= C_p^{K}(B,B^{\bar j}).
\end{split}
\]
These are local at each rational prime, not only identities
after a product over all places. In an unramified extension of
residual degree \(f\), the norm of \(p^e u\) has valuation \(fe\)
and divided unit \(N(u)\). The quadratic character of \(u\) in
the larger residue field is the character of \(N(u)\) downstairs,
and the character of a base-field unit is raised to \(f\) upstairs.
Substitution in the tame Hilbert formula proves the first identity,
with multiple places combined by bilinearity. The second applies
that calculation to the product of all \(H\)-translates. At \(q\)
the identities for the actual inputs both have zero bits because
the critical values are units; the same is true of the shift below.

Because \(|H|=q\) is odd, averaging and inflation split the upper
self word into its descended word \(C_p^K(B,B^{\bar j})\) and a
kernel part. If the relative Frobenius at \(p\) is nontrivial,
it equals \(H\), so the upper word is constant on each \(H\)-coset
and the kernel part vanishes. The #706 collision-only equations
thus break up exactly into a \(2\times2\) system on the two weights
\(a,B\) in the lower field and a separate upper-only kernel word.
Mixed equations cannot probe any of the upper kernel coordinates.

### Recovery from the mixed word

Suppose \(p\) splits completely in \(K\) and the upper values
are units. Index the lower places cyclically. Let \(e\) be the
lower valuation-parity word and \(u\) the Legendre bit word of \(B\)
there. The mixed word is the cyclic correlation of \(e,u\).
After reversing one of the words this is multiplication in
\(\mathbb F_2[T]/(T^{q-1}-1)\). If \(U\) is a unit in this ring,
the entire mixed word determines the entire lower depth-parity
word, not just its augmentation. It also gives faithful recovery
on every projected ideal of this ring.

## The original shifted control passes all self equations

At the exact derivative-preserving shift of [#695](https://github.com/porarrirr/yamamura-conjecture/pull/695),
\(n=25\) has sole collision prime 31, locally square determinant
and the old Hasse pair \((-1,+1)\). The replay independently
recovers its scalar pencil, CRT class and exact local normalized
unit. Lower contacts are 2 and 4 at depth one. **All lower self
pairings pass**, by the split tame symbol formula, and all upper
self pairings also pass (upper units). But the upper-to-lower
norm units at \(2,4,8,16\) are \(12,16,27,23\bmod31\) (the weight
is divided by the common unit \(L\)). Their Legendre word
\((1,0,1,1)\) has odd augmentation, so it is a unit in
\(\mathbb F_2[T]/(T^4-1)\). The mixed word is \((1,1,0,0)\).
Hence the mixed equations are strictly stronger than both
complete self families together with the old Hasse signs.
This separation is on a shifted polynomial, not a claimed
counterexample at the actual constant one.

## Actual prime square and synchronized inflation

Take \(q=7307,p=102299,n_0=q^2\). The upper norm character word
has 7,306 coordinates, of which 3,655 are 1. Its gcd with
\(T^{7306}-1\) is 1, so **all 7,306 lower coordinates are recoverable**.
The actual two odd contacts give projected mixed cyclic rank
3,360 for the product of the order \(2,13,281\) differences;
the projected word has 3,724 nonzero coordinates. This gives
a mixed constraint in addition to the lower self constraint of
#706. The projected word vanishes at every prime not completely
split downstairs, whether or not it splits upstairs. It therefore
forces a completely split companion downstairs with odd ideal
depth in at least one of the two layers. No conclusion about
isolation or full splitting upstairs follows.

The word calculation uses the normalized input \(pF_{n_0}\).
Write \(b_0=\lfloor n_0/p\rfloor=521\) and
\(K_0=\sum_{j=1}^{b_0} X^{j-1}/j\). Since \(v_q(p-1)=1\),
\(X^q-y\) is irreducible for primitive lower \(y\); its roots
are primitive \(q^2\)-th roots and their Frobenius orbit has
length \(q\). The upper unit norm at \(y\) is
\(y\operatorname{Res}(X^q-y,K_0)\bmod p\).
This uses just \(X^q\bmod K_0\) and a resultant of degree at
most 520, not a polynomial of degree \(n_0\).

The same mixed recovery occurs for a bounded-gap set of even
exponents \(k\), at actual strict-Q3 \(n=q^k\), replacing the
upper value by the conductor-\(q^k\) value. It suffices to use
the same recurrence as #701: put
\(J=p\operatorname{lcm}_{1\le d\le b_0+2}(p^d-1)\), so
\(v_q(J)=1\), and impose \(k\equiv2\) modulo an even multiple
of the order of \(q\bmod J/q\). Keep the dyadic phase in Q3
and take a sufficiently small positive displacement of the
\(p\)-phase from the anchor so that
\(\lfloor q^k/p^{a-1}\rfloor=n_0\), \(a=\lfloor\log_p(q^k)\rfloor\).
This open set is visited with bounded gaps in the exponent
progression: its torus orbit closure contains arbitrarily small
returns with nonzero displacement in the irrational \(p\)-coordinate,
and inversion chooses the positive side. Compactness of the orbit
closure gives bounded gaps to any nonempty open subset. The
lower stationary pair and divided digits then agree with the
inflated control of #695/#701 (the constant term disappears
modulo \(p^2\), subtracting one from each anchor digit)
and the regular resultant stays unchanged.

Now \(q^{k-1}\equiv q\bmod J\), by CRT. So
\(X^{q^{k-1}}\bmod K_0=X^q\bmod K_0\), and the leading-coefficient
correction is the same since \(p-1\mid J\). The fiber
\(X^{q^{k-1}}-y\) is irreducible, again by its Frobenius orbit
length (LTE with \(v_q(p-1)=1\)). Frobenius \(p^a\) in the
normalized harmonic reduction does not change the resulting
norm in \(\mathbb F_p\). Thus the *entire* top relative norm word,
its invertibility, and the projected mixed rank persist.
The unit scalar from replacing \(p^aF_n\) by \(L_nF_n\) can
only add a constant word. This changes neither the mixed word
with even lower parity weight nor the invertibility: the
all-ones polynomial is divisible by every irreducible factor of
\(T^{q-1}-1\), since \(q-1\) is even.

Replay \`python3 Yamamura/Research/check_collision_norm_blocks.py\`.
Python 3.12.16/FLINT 0.9/SymPy 1.14 verifies the shifted control,
all actual coordinates, eight direct fiber resultant comparisons,
a cyclic Bezout gcd, and the projected mixed rank. Lean verifies
odd-size averaging, the kernel splitting implication, and unit
recovery; the local-field link and infinite transport are written.
Open: rule out matching of the forced mixed and self words on
distinct collision primes uniformly, or show an isolated contributor.
