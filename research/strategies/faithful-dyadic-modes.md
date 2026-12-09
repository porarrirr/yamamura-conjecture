# Faithful dyadic modes force actual odd support at split primes

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7566499527)),
#465/#471/#472/#485/#486. Mathematical research, target/exploration.
Relative to the cubic contrast of #465 this retains an exact cyclic
equation, uses general dyadic S-units instead of generators of individual
prime powers, and separates the faithful mode from modes that descend to
proper subfields. It supplies new restrictions on actual primes; it does
not assume those primes have odd **rational** valuation.

## 1. An exact equivariant Hilbert-reciprocity identity

Let \(E/\mathbb Q\) be real cyclic of odd degree \(m\), with
generator \(\sigma\), and 2 completely split. Let \(T\in\mathcal O_E\)
be totally positive, \(T\equiv1\pmod4\). Let \(\gamma\in E^\times\)
have valuation zero at every odd place; we impose no class-number
assumption and do not require \((\gamma)\) to be a power of one
prime. Choose a dyadic prime \(\lambda_0\) and label all its translates
by \(\lambda_j=\sigma^{-j}\lambda_0\), \(j\in\mathbb Z/m\).
Define binary vectors
\[
 a_j=v_{\lambda_j}(\gamma)\bmod2,\qquad
 t_j=((T-1)/4\bmod\lambda_j)\in\mathbb F_2 .
\]
For odd rational \(p\), choose \(w_0\mid p\) and use
\(w_j=\sigma^{-j}w_0\). Let \(H_p\le\mathbb Z/m\) be its
decomposition subgroup (allowing ramification), put
\(x_{p,j}=v_{w_j}(T)\bmod2\) on \(\mathbb Z/m\,/H_p\), and let
\(b_{p,i}\) be the binary quadratic-residue symbol of
\(\sigma^i\gamma\) at \(w_0\). The latter is \(H_p\)-invariant
because Galois automorphisms of the residue field preserve its
quadratic character.

Apply the quadratic Hilbert product formula to
\((\sigma^g\gamma,T)\) for all \(g\). At an odd place the first
input is a unit, so the exponent of the symbol is the second
input's valuation times the residue character. At a dyadic place,
\(T\equiv1\pmod4\) is either trivial or the unramified quadratic
class, giving exponent \(t_j a_{j+g}\). Real signs are trivial
because \(T>0\). Thus
\[
 \sum_j t_j a_{j+g}
   =\sum_{p\ne2}\sum_{j\ ({\rm mod}\ H_p)}x_{p,j} b_{p,j+g}.
\]
Only finitely many terms contribute. Equivalently, in
\(\mathbb F_2[X]/(X^m-1)\), with upper-case letters the coefficient
polynomials and any lift \(\widetilde X_p\) using one representative
per coset, this is the **exact identity**
\[
 \boxed{S(X)=A(X)t(X^{-1})
             =\sum_{p\ne2} B_p(X)\widetilde X_p(X^{-1}).}
\]
The summands do not depend on the chosen representatives. Standard
local symbols and the product formula: [Milne, Class Field Theory,
Chapter VI](https://www.math.mcgill.ca/darmon/courses/18-19/cft/refs/milne.pdf#page=252).

## 2. Characterwise moving-prime selection and a square obstruction

Let \(f\) be an irreducible factor of \(X^m-1\) over \(\mathbb F_2\),
and \(\xi\) a root of order \(d\mid m\). Suppose \(S(\xi)\ne0\).
Some odd rational prime \(p\) has
\(B_p(\xi)\widetilde X_p(\xi^{-1})\ne0\). Since a fixed column
satisfies \((X^h-1)B_p(X)=0\) for \(h\in H_p\),
necessarily \(H_p\subseteq\ker(j\mapsto\xi^j)\). The prime splits
completely in the degree-\(d\) subfield. In a faithful mode (\(d=m\))
it splits in **all** of \(E\), not merely in a smaller subfield.

There is also an auxiliary Kummer restriction. The cyclic space
of conjugate squareclasses of \(\gamma\) is a quotient of the
semisimple regular module over \(\mathbb F_2\) (each mode occurs
once). At selected \(f\), the reciprocal mode \(f^*\) of this
space is present: its dyadic parity projection is nonzero because
\(A\bmod f\ne0\), with inversion from the labels
\(\sigma^{-j}\lambda_0\). Equivalently, the residue functional
on this mode pairs with \(B_p\) at \(f\). Indeed
\(\sum_i b_{p,i}v_i\) is the constant coefficient of
\(B_p(X)V(X^{-1})\) in the group ring, and this pairing identifies
the reciprocal components. For a faithful mode, the selected
split prime has nontrivial Frobenius in the elementary quadratic
extension of \(E\) cut out by that reciprocal mode. This
extension has degree \(2^{\deg f}\) over \(E\), is Galois over
\(\mathbb Q\), and is unramified at odd places over \(E\) because
all the generators are odd-place units. No appeal to a density
argument is needed for existence.

If \(N_{E/\mathbb Q}(T)\) is a square, every rational-prime
parity column has even total weight because all residue degrees
in \(E\) are odd. Thus the selected prime has **at least two
distinct odd places of \(E\)**. This provides an exact
square obstruction whenever no such marked prime lies in the
actual collision support. Nonzero modes can be witnessed by
the same prime; the argument does not count them as distinct.

More explicitly for the actual prime-square setting of §3,
exclude \(2,q\). A projected odd place requires an odd-depth
primitive real trace orbit in that label: the local primitive
normalization divides out an even depth (#479/#486), and odd
Frobenius order gives split reciprocal choices. If a faithful
selected prime has odd order \(f_0=\operatorname{ord}_q(p)\),
each of the two labels under the square hypothesis consequently
requires at least \(f_0\) active geometric traces. Thus
\[
 p\mid d_{N-2f_0+1}
\]
in the exact ascending Smith filtration \(d_1\mid\cdots\mid d_N\)
of #486, provided \(2f_0\le N\); otherwise no paired witness can
occur there. It is not enough that a prime divides an auxiliary
pencil discriminant at an unrelated slope. Filters for different
modes can be applied separately.

## 3. Actual Q3 powers, with strict above-degree conclusions at 331² and 673²

Let \(q\) be the odd prime conductor, \(n=q^{2h}\) in Q3,
\(A_d=LF_n(\zeta_d)\), \(V_d=A_d\bar A_d\). Use the exact
totally positive push
\[
 T=\prod_{j=1}^{2h}N_{K_{q^j}^+/E}(V_{q^j}).
\]
Its rational norm represents the discriminant squareclass.
Nonvanishing can also be seen directly: multiplying \(F_n(z)\)
by \(1-z\) gives 1 minus a convex combination of
\(z^2,z^3,\dots,z^{n+1}\), with all weights positive, so a
nonidentity point of the unit circle cannot be a zero.

Use the mod-8 computation of #465, with \(M\) the maximal
power of 2 at most \(n\) and \(z=\zeta_d^{M/4}\):
\[
 V_d\equiv1+4(z^3+z^{-3}+z^4+z^{-4})\pmod 8.
\]
The trace of these characters vanishes on the last order-\(q\)
layer for \(j\ge2\) (all our \(q>3\)); it descends at \(j=1\)
to Gaussian periods in \(E\). The powers of 2 in the
exponents act trivially on \(E\). If \(\eta_i\) is the sum
over the \(i\)-th class generated by the displayed primitive
root modulo \(q\), then
\(t_j=(\eta_j+\eta_{j+[3]})\bmod\lambda_0\).
This is the exact Q3 digit, independent of \(h\).

The period products are counted in the \(q\)-th roots with
constant \(1=-\sum_i\eta_i\). They give exact integer
multiplication determinants. Independence of the periods
over \(\mathbb Q\) follows because the only possible degree-\(q-1\)
polynomial relation on a primitive root would be a multiple
of \(\Phi_q\), whereas a relation among the periods has
constant coefficient zero. For dyadic evaluations the script
lifts a primitive \(q\)-th root to the unramified ring modulo
\(2^{12}\); this resolves every valuation in the table.

| \(q\) | \(m\) | \(\gamma\) | \(N\gamma\) | \(a\) (exponents of nonzero coefficients) | faithful modes of \(S\) |
|---:|---:|---|---:|---|---|
| 127 | 9 | \(\eta_0\) | \(-32\) | 2, 3, 8 | \(X^6+X^3+1\) |
| 151 | 5 | \(\eta_0\) | \(-128\) | 0, 1, 4 | \(\Phi_5\) |
| 331 | 11 | \(\eta_0+\eta_1+\eta_4\) | \(2^{19}\) | 4, 5, 6, 7, 8 | \(\Phi_{11}\) |
| 673 | 7 | \(\eta_0+\eta_3\) | \(2^{16}\) | 0, 3, 4, 6 | both irreducible factors of \(\Phi_7\) |

At conductor 127 the faithful degree-9 cut is stronger than
splitting only in the cubic subfield. With odd cyclotomic
order the eligible classes modulo 127 have order dividing
7 rather than 21. At conductors 331 and 673 the same exact
selection gives the following **above-degree** restrictions
at \(n=q^2\), both in Q3.

For every odd \(p\le n\) splitting in \(E\), check the following.
At \(p=q\) the last denominator makes \(A_d\) a unit (and \(p=q\)
does not split in \(E\)). For even cyclotomic order, the residue
degrees of \(N_{K_d/E}A_d\) are even, so all projected valuations
are even. For odd order, let \(p^e\le n<p^{e+1}\) and
\(D=\lfloor n/p^e\rfloor\). The reductions of \(p^eF_n\)
away from zero are the short log values
\(H_D=\sum_{j=1}^D X^{j-1}/j\), up to Frobenius and a nonzero
monomial. The script checks both
\(\gcd(H_D,(X^n-1)/(X-1))=1\) and the separate two-conductor
checks via binary geometric series. Counts:

| \(n\) | split odd \(p\le n\) | odd order | nonconstant short logs | singular rows |
|---:|---:|---:|---:|---:|
| 109561 | 934 | 462 | 250 | 0 |
| 452929 | 5432 | 166 | 84 | 0 |

Hence for **actual** \(n=331^2\), there must be an odd projected
prime \(p>n\) of nontrivial Kummer Frobenius in a degree-\(2^{10}\)
extension of the degree-11 real field. Its cyclotomic residue
lies in the order-15 subgroup of \((\mathbb Z/331)^\times\),
rather than the full quadratic-residue subgroup. For
**actual** \(n=673^2\), both degree-three binary modes force
such support at \(p>n\) splitting in the degree-7 field, in
the classes \(\{1,255,417\}\) modulo 673. Each mode has its
own degree-8 Kummer extension over \(E\); if there is only
one contributing prime it must be nontrivial in both.
These restrictions on actual support follow from reciprocity,
not from a search for a likely prime. They do not yet exclude
even rational cancellation above degree.

## Replay and the remaining obligation

Run `python3 Yamamura/Research/check_faithful_dyadic_modes.py`
with python-flint and SymPy. The Lean module checks the
elementary fixed-column Fourier annihilation and marked-column
extraction; the Hilbert identity and its actual cyclotomic
application are written proofs. A complete proof still needs
a uniform exclusion of the marked paired columns inside the
exact Smith support, or an independent odd rational witness.
