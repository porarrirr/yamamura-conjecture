# Reciprocal dyadic pairs obstruct real quadratic primitive content in Q3

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7652131430).
This is the real-quadratic counterpart of [#789](https://github.com/porarrirr/yamamura-conjecture/pull/789).
Inversion *preserves* rather than exchanges quadratic cosets, giving
a different obstruction at modulus 8.

## Gate

Let $q\equiv1\bmod4$ be prime, $n=q^{2e}$ with $e\ge1$, and
$3\cdot 2^{k-1}<n<7\cdot 2^{k-2}$. Put $A=L_nF_n$ and
$$
 K=\mathbb Q(\sqrt q),\quad
 C=\prod_{i=1}^{2e}N_{\mathbb Q(\zeta_{q^i})/K}(A(\zeta_{q^i})),
 \qquad c=\operatorname{cont}_{\mathbb Z}(C)>0.
$$
The actual quadratic norm satisfies
$$
 C\bmod8\mathcal O_K=
 \begin{cases}
  1 &(3/q)=+1,\\
  5 &(3/q)=-1.
 \end{cases}
$$
If the full discriminant is rationally square, one must have
$c\equiv1\bmod4$ and $(c/q)=+1$. If in addition $q\equiv1\bmod8$,
one has the stronger condition $c\equiv C\bmod8$.
In particular **for $q\equiv17\bmod24$, a square requires
$c\equiv5\bmod8$**. These are sufficient obstructions to global
squareness, not converses or a claim that all odd-square cases satisfy
the obstruction.

## Why the real primitive part is a literal square

All the relative norms in $C$ are totally positive (each local
archimedean factor pairs with its complex conjugate inside the same
relative coset). The original discriminant and $N(C)$ differ by a
rational square. Modulo both 2 and $q$, the harmonic stationary
weights are unit monomials, so $\gcd(c,2q)=1$ and $(C)$ has no ramified
prime divisor. If $N(C)$ is square, the primitive part $C/c$ has
square principal ideal: inert primes are excluded by primitivity;
at split primes at most one of the two exponents can be positive
and hence it is even.

For completeness, every totally positive unit $u$ of $K$ is a square.
Its norm is 1, and $\beta=1+u$ satisfies $\beta/\bar\beta=u$.
Thus $(\beta)$ is conjugation-invariant. Such an ideal is a positive
rational principal ideal times a power of the sole ramified ideal,
and the latter is principal with generator $\sqrt q$. Consequently
$\beta=a(\sqrt q)^j v$ for $a\in\mathbb Q_{>0}$ and a unit $v$.
Total positivity gives $N(v)=(-1)^j$, so $u=v^2$.
It follows that a fundamental unit has norm $-1$ (a norm-one
fundamental unit chosen positive would be totally positive and
would contradict its being a generator).
The ordinary class group has no 2-torsion: if $D=(\alpha)\bar D$
represents a two-torsion class, then $|N(\alpha)|=1$.
Multiply by a norm-minus-one unit if necessary, write
$\alpha=\beta/\bar\beta$ by the usual quadratic norm-one identity,
and reduce to a conjugation-invariant fractional ideal, which is
principal as above. The square-root ideal of $(C/c)$ is therefore
principal. Since $C/c$ is totally positive and all totally positive
units are squares, we have $C=c\,v^2$ in $\mathcal O_K$.

At the prime above $q$, each critical value reduces to $L_n/n$.
Its exponent $(n-1)/2$ in the full half norm is even, so the unit
$C$ has square residue. From $C=c\,v^2$ we obtain $(c/q)=+1$.

## Reciprocal product, not a scalar dyadic norm test

Reindex the roots using $z=x^{2^{k-2}}$, and remove the monomial
$z^4$ from the normalized weight. The leading digits in strict Q3
give
$$
 2^kF_n(x)/z^4
   \equiv 1+2z^{-2}+6z^2+4(z^{-3}+z^{-1}+z)\pmod8 .
$$
The constant term vanishes since $k\ge4$. The factor $L_n/2^k$
is odd and has even exponent in the half norm, so its contribution
is 1 modulo 8. The relative norm of the odd-order root-of-unity
monomial in the real field is 1.

Inversion preserves each quadratic coset because $(-1/q)=+1$.
For one reciprocal pair the two normalized weights multiply to
$$
 1+4(z^{-3}+z^3+z^{-4}+z^4)\pmod8 .
$$
Adding over all pairs leaves precisely the half-coset sum of
$z^3+z^4$. All conductors above $q$ give zero such sums because the
trace from $q^i$ to $q$ of a unit power of a primitive root is zero.
For conductor $q$, the two sums are on the same quadratic coset
when $(3/q)=+1$, so their total is even; if $(3/q)=-1$ they occupy
opposite cosets and their total is $-1$. This proves the displayed
uniform congruence for $C$. Squaring the rational scalar residue
would lose this distinction: both $1^2$ and $5^2$ are 1 modulo 8.

If $C=c\,v^2$, then $v^2\equiv1\bmod2$, and the reduced ring
$\mathcal O_K/2$ forces $v\equiv1\bmod2$. Thus $v^2\equiv1\bmod4$.
If 2 splits, $\mathcal O_K/2=\mathbf F_2\times\mathbf F_2$, so with
$v=1+2t$ the residue of $t^2+t$ is zero, and $v^2\equiv1\bmod8$
as well. This yields the claimed content congruences.

## Exact anchor checks

For actual degrees $25,841,1681$ (all strict Q3), exact paired
quadratic coordinates give $C\equiv5\bmod8$ in all three cases,
and contents $31,1,1$ respectively. Thus:

- At $25$, $c=31$ fails $c\equiv1\bmod4$. This is real nonempty
  opposite-coset collision support, not a collision-free example.
- At $1681$, $q=41$ splits at 2 and $c=1$ fails $c\equiv5\bmod8$.
- At $841$ the content passes these necessary tests, demonstrating
  that this criterion alone does not settle every degree.

Two independent fully split modular products check both embeddings
at each of the three degrees. Use the pinned relative helper from
[#785](https://github.com/porarrirr/yamamura-conjecture/blob/ff88c4d61935246ae023278fcbeb65d603c02b2c/Yamamura/Research/check_q79_relative_base.py)
on the Python path, then:

    python3 Yamamura/Research/check_real_quadratic_content_mod8.py
    python3 scripts/verify.py

Lean checks the reciprocal-pair identity, split square-unit
algebra and the strict anchor interval. The number-field
factorization and dyadic content obstruction are written arguments.
Remaining: prove useful uniform restrictions on the actual content,
or exploit the other sign and angular constraints when this gate
does not decide a prescribed degree.
