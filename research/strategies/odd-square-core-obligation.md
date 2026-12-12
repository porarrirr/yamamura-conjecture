# The unresolved odd-square arithmetic obligation

Scope: [root issue #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7652429077), branch `research/odd-square-core`, based on main `2e4a39e2a621c803830f8fd03e4ae43db4901d93`.

The requested assertion is

\[
\forall m\ge3,\quad m\text{ odd}\quad\Longrightarrow\quad
\operatorname{Disc}(F_{m^2})\notin\mathbb Q^{\times2},\qquad
F_n(X)=1+\sum_{j=1}^n X^j/j.
\]

**This assertion remains unproved in this change.** The accompanying
[integration note](odd-square-galois-connection.md) and Lean module prove
its exact implication for the actual Galois group; they do not manufacture
an arithmetic witness. The reductions below identify what a successful
core proof must establish and why the inspected candidate arguments do
not establish it. No new degree coverage is claimed.

## 1. An exact positive-integer version of the assertion

Put

\[
L_n=\operatorname{lcm}(1,\ldots,n),\quad
A_n=L_nF_n\in\mathbb Z[X],\quad
G_n=F_n'=1+X+\cdots+X^{n-1},
\]

and define the *actual* integer critical product

\[
P_n=\operatorname{Res}(G_n,A_n)
 =\prod_{\substack{\zeta^n=1\\\zeta\ne1}} A_n(\zeta).
\]

The integrality follows either from the Sylvester determinant or the
integral resultant. The product formula uses that `G_n` is monic.

For completeness, nonvanishing does not need an assumed Galois group.
For `n >= 2`,

\[
(1-z)F_n(z)
=1-\sum_{j=2}^n\frac{z^j}{j(j-1)}-\frac{z^{n+1}}n.
\]

The positive weights on the right sum to one. If `|z| < 1`, their
weighted sum has modulus strictly less than one. If `|z| = 1` and that
weighted sum equals one, equality forces every displayed power of `z`
to equal one. The powers 2 and 3 both occur, including when `n = 2`,
so `z = 1`. But `F_n(1) > 0`. Thus `F_n` has no zeros in the closed
unit disk. In particular every factor in the critical product is
nonzero. For odd `n`, all the nonidentity roots pair with their distinct
complex conjugates, so `P_n > 0`.

The leading coefficient of `F_n` is `1/n`, and the resultant changes
under multiplication of its second argument by `L_n` by the factor
`L_n^(n-1)`. Since `n(n-1)` is even, swapping `F_n` and its derivative
introduces no sign. Therefore

\[
\operatorname{Disc}(F_n)
=(-1)^{n(n-1)/2}\frac{nP_n}{L_n^{n-1}}.
\tag{1}
\]

This is the standard critical-product formula in
[Cullinan--Gajek-Leonard, INTEGERS 25 (2025), A39, equation (6)](https://math.colgate.edu/~integers/z39/z39.pdf).
Existing formalizations include [#124](https://github.com/porarrirr/yamamura-conjecture/pull/124)
and the actual conductor-product identity in
[#539](https://github.com/porarrirr/yamamura-conjecture/pull/539).

If `n = m^2` and `m` is odd, then `n = 1 mod 8`, and (1) becomes

\[
\boxed{
\operatorname{Disc}(F_{m^2})
=\left(\frac{m}{L_{m^2}^{(m^2-1)/2}}\right)^2 P_{m^2}.
}
\tag{2}
\]

The prefactor is a nonzero rational square. A rational square that is
an integer is an integer square: in a reduced expression `(a/b)^2`,
integrality forces `b = 1`. Consequently the requested assertion is
equivalent to

\[
\boxed{\forall m\ge3\text{ odd},\quad P_{m^2}\notin\mathbb Z^2.}
\tag{3}
\]

Since `P_(m^2)` is a positive integer, (3) is also equivalent to the
existence, for each such `m`, of some rational prime `p` for which
`v_p(P_(m^2))` is odd. This is an exact reformulation, not a proof of
that existence.

## 2. Why individual conductor factors do not settle the problem

The factorization of `G_n` into cyclotomic polynomials gives

\[
P_n=\prod_{\substack{d\mid n\\d>1}}R_{n,d},\qquad
R_{n,d}=\operatorname{Res}(\Phi_d,A_n).
\tag{4}
\]

For odd `n`, each factor is a positive integer by the same conjugate
pairing. Crucially, every factor in (4) uses the same degree-`n`
polynomial `A_n`. It is not the critical product for the shorter
polynomial `F_d`.

At a prime square, (4) has two factors:

\[
P_{q^2}=R_{q^2,q}R_{q^2,q^2}.
\]

Let `a = R_(q^2,q)`, `b = R_(q^2,q^2)`, and `g = gcd(a,b)`. The exact
cancellation condition is

\[
ab\in\mathbb Z^2
\quad\Longleftrightarrow\quad
a/g\in\mathbb Z^2\ \text{and}\ b/g\in\mathbb Z^2.
\tag{5}
\]

Indeed `a/g` and `b/g` are coprime positive integers, and
`ab = g^2(a/g)(b/g)`. Thus a nonsquare individual factor need not
survive in the full product. For example, `2*2 = 4`; the actual
problem is to rule out the analogous *complete* cancellation in
the harmonic products, not to assume it cannot happen.

For composite odd `m`, equation (4) has more conductor factors.
A proof restricted to `m = q` prime would not prove the user's
quantifier over all odd `m`. No reduction from arbitrary odd `m`
to prime roots is established here.

## 3. The precise surviving dyadic range

The kernel-checked calculation of
[#168](https://github.com/porarrirr/yamamura-conjecture/pull/168),
pinned at `a9aa3b6dacc1d18e366a92736da6651fe9ea9e09`, gives critical-product
residues `3,7,1,5 mod 8` in the successive quarters of a dyadic interval
containing an odd degree `n >= 9`. Hence odd square degrees outside the
third quarter already have a nonsquare discriminant by this test.

For odd squares, the surviving range can be written

\[
\frac32\,2^k<n<\frac74\,2^k,
\qquad 2^k\le n<2^{k+1}.
\tag{6}
\]

Its endpoints cannot be odd squares of degree at least nine. Inside
(6), the normalized 2-adic unit is `1 mod 8`, so raising the 2-adic
precision cannot turn that actual 2-adic square into a nonsquare.

Adding any one fixed finite bank of odd primes does not supply a
uniform argument either. See the actual local-square escape results
[#14](https://github.com/porarrirr/yamamura-conjecture/pull/14) and
[#612](https://github.com/porarrirr/yamamura-conjecture/pull/612), the latter
pinned at `0bf869b2d7ad6362aa33e75784e5bb54211aeab7`. These are obstructions
to those selectors, not counterexamples to the conjecture. Their analytic
counting and full local-field assembly should be distinguished from
the explicitly listed Lean-checked components of those PRs.

## 4. The recent Hasse/content conditions are compatible

For the imaginary-quadratic prime-power route, the exact split formula
in [#792](https://github.com/porarrirr/yamamura-conjecture/pull/792),
pinned at `ab181b4cb6f98acb33dad2719e9517a631b454a0`, yields, under a
rational-square hypothesis,

\[
\prod_{p\ne2,q}R_p=\left(\frac qc\right)E.
\]

Here `c` is the actual quadratic content and `E` retains the split
inverse-orbit parity mismatches. In strict Q3 the existing necessary
conditions give both the left side and the Jacobi factor equal to
`-1`. The remaining equation is `E = +1`. It is consistent. Counting
these two negative signs as independent contradictory obstructions
would reuse the same information.

The actual examples documented in that PR show that content alone
does not determine the split ratio. They disprove the simplified
formula, not the requested non-square theorem. A successful proof
must constrain the remaining data using additional properties of
the actual harmonic coefficients, or construct an independent odd
valuation of the full product (4).

## 5. Connection to the fixed Galois statement

The new `OddSquareGaloisConnection.lean` derives, with no discriminant
assumption, irreducibility, separability, nonzero discriminant and
alternating-group containment for every square degree `m^2`, `m >= 3`.
It then consumes exactly the user's discriminant assertion to obtain

\[
\operatorname{Gal}(F_{m^2}/\mathbb Q)\cong S_{m^2}.
\]

This is a checked standalone integration of existing structural
theorems, including degree nine; it is not new arithmetic coverage.
[#250](https://github.com/porarrirr/yamamura-conjecture/pull/250) already
documents a larger composition with numerical coverage. The present
module explicitly handles the distinction between nonzero rational
squares and Lean's `IsSquare` and isolates the all-odd-square premise.

Even if (3) is proved, the inspected all-degree route still has
separate nonsquare-degree analytic hypotheses in
[#223](https://github.com/porarrirr/yamamura-conjecture/pull/223) and
[#250](https://github.com/porarrirr/yamamura-conjecture/pull/250).
They are documented in the integration note and must remain visible.

First unresolved mathematical goal: prove (3), in particular the
actual noncancellation assertion inside (6), for every prescribed
odd root, including composite roots. No formal declaration of this
assertion has been added.
