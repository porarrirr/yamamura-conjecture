# Effective first-band exclusion of *every* nontrivial cheap overlap

[Issue #870](https://github.com/porarrirr/yamamura-conjecture/issues/870), graph
`odd-prime-witness`. This is a **conditional** consequence of exactly the two
[analytic estimates in #252](../../Yamamura/Research/EffectiveGrhNonsquare.lean),
`SchoenfeldPsiBound` and `GrenieMolteniQuadBound`. The latter quantifies over
**every** squarefree integer $d>1$ with $d\equiv1\pmod4$; it does not require
$d\le n$, or a Band-2 conductor, or a relation between $d$ and $n$.
Neither estimate is discharged here. No new GRH axiom is used.

[#301](https://github.com/porarrirr/yamamura-conjecture/pull/301) gives a stronger
*asymptotic* smoothed mass bound. The point here is an explicit nonsmoothed
cutoff **throughout the present residual range**, using the existing interfaces,
and its implication even when the additional internal sites of
[#882](https://github.com/porarrirr/yamamura-conjecture/pull/882) have arbitrary multiplicity.

## Quantitative dichotomy

Take a prime $q\ge1\,284\,239$, $n=q^2$ in strict Q3,
$A=\operatorname{lcm}(1,\ldots,n)F_n$ with the actual constant term 1, and
$R=\operatorname{Res}(\Phi_q,A)$, $S=\operatorname{Res}(\Phi_{q^2},A)$.
For either $T=R,S$ let $d$ be the positive squarefree part of $T$.
Under the two estimates,
$$
  d=1\qquad\text{or}\qquad
  \log d>\frac{\sqrt n}{\log n}=\frac q{2\log q}.
$$

Indeed, $R,S$ are positive, and both are $1\bmod8$ by
[the inverse-pair calculation, §5](fixed-prime-pair-removal.md).
Thus also $d\equiv1\bmod8$.
For every prime $n/2<\ell<n$, reduction gives
$A(X)\equiv (\operatorname{lcm}(1,\ldots,n)/\ell)X^\ell\pmod\ell$,
a unit times a monomial. Evaluation on the primitive roots in either conductor
gives a nonzero square modulo $\ell$: there are evenly many roots and their
product is 1. Therefore $\ell\nmid d$ and $d$ is a square modulo $\ell$.
This uses the actual coefficients and works for *each* conductor, not just
the product (whose first-band sign gives no information at odd squares).

Let $d>1$, $J=\log n$ and $y=\sqrt n$. The preceding primes contribute
$2\log\ell$ each to $\psi_{\mathbf Q(\sqrt d)}(n)-\psi_{\mathbf Q(\sqrt d)}(n/2)$;
all other terms are nonnegative. Since $n$ is composite the right endpoint
does not matter. As in [#252](effective-grh-nonsquare-complete.md),
$\psi(n)-\theta(n)\le \log4\,(y+(J/\log2)n^{1/3})$.
Use $\theta(n/2)\le\psi(n/2)$ and the two explicit estimates at both
endpoints. Bounding $\log(n/2)$ by $J$, $\sqrt{n/2}$ by $y$ and dividing by $y$ gives
$$
 \frac y2\le
 \left(\frac J\pi+4\right)\log d + \frac{J^2}\pi +8+
 2\log4\left(1+\frac{J}{\log2}n^{-1/6}\right)
 \le \frac{10}{21}J\log d+J^2.
$$
Here $J\ge28$ since $e^{14}<2.72^{14}<1\,284\,239$;
$\pi>3$ gives $J/\pi+4\le10J/21$ and
$J^2/3+12+4J\le J^2$. Also $J^2\le y/100$:
$u\mapsto\log u/u^{1/4}$ is decreasing for $u\ge e^{28}$
and $28/e^7<1/10$ since $e>5/2$.
If $J\log d\le y$, the right side is at most
$(10/21+1/100)y<y/2$, a contradiction.

## Consequences for the actual overlap

Write $D=\gcd(r,s)$ for the **total** overlap after
[internal pairing](fixed-prime-pair-removal.md), so
$R=m_a^2r, S=m_b^2s$. If $RS$ is square then
$r=D u^2, s=D v^2$ because $r/D$ and $s/D$ are coprime.
Thus $\operatorname{sf}(R)=\operatorname{sf}(S)=\operatorname{sf}(D)$ and
either **$D$ is square** or $D>\exp(q/(2\log q))$.
For $1<D\le 10^7n+1$, [#881](https://github.com/porarrirr/yamamura-conjecture/pull/881)
gives that $D$ is prime, excluding the square alternative. Moreover
$10^7n+1\le n^2$ and $2J^2\le y/50<y$ exclude the second alternative.
Consequently **every nontrivial total overlap in the cheap window implies
$RS$ is nonsquare**, with no restriction on how many other primes or
upper real places carry even aggregate parity. The same argument applies
to $\gcd(R,S)$ if it is nonsquare and at most $n^2$.

This does **not** say $D=1$ or $D>\exp(q/(2\log q))$ without qualification:
a large square overlap may occur between the two cutoffs.
For $D=1$ the remaining square case is exactly $R,S$ individually square.
It is excluded whenever either layer has a nonsquare unit at a prime.
For example if $2\cdot3^a\le n<3^{a+1}$ and $q\equiv2\pmod3$,
then $R\equiv\Phi_q(1)=q\equiv2\pmod3$.
If $2\cdot13^a\le n<3\cdot13^a$ and $q\equiv5,11\pmod{12}$,
then $R$ has the nonsquare class of $(2^q+1)/3$ modulo 13
(respectively $11,7$), because the reduced nonmonomial factor is
$1+X^{13^a}/2$. Neither test alone asserts that $RS$ is nonsquare.
The first open tasks are to force an individual nonsquare in general
when $D=1$ or square, and to bound or separate larger nonsquare overlaps.

## Checked layers and an unconditional fixed-degree control

`Yamamura/Research/FirstBandConductorSquare.lean` verifies the exact
first-band monomial and the square-unit resultant for every conductor
index greater than 2. `CheapKernel.lean` verifies the analytic deduction
with the two explicit hypotheses left in the statement.
`ActualKernelBound.lean` wires the actual squarefree decomposition of a
conductor resultant into the analytic deduction. The strict-Q3 modulo-8
input and the application to the pair-removal overlap use the attached
paper argument, not a new Lean proof of those steps.

At the fixed residual-size prime $q=1{,}284{,}263$ (not asserted to lie in
the residual set), the same cheap-overlap exclusion can be checked
without the analytic assumptions. A prime cheap kernel must have the
form $p=1+kq^2$ with $8\mid k$, $0<k\le10^7$, and $k\not\equiv2\pmod3$.
The checker keeps composite candidates too, discarding only perfect squares
which cannot be prime. It then tests the exact Jacobi symbol at
successive primes $\ell$ in $(n/2,n)$, checked by trial division.
A viable prime kernel must have symbol $+1$ each time. All 833,333
candidates were eliminated by 19 primes, from $824665726589$ through
$824665727021$. This is a fixed-degree check, not a uniform proof of
the analytic estimates.

```sh
g++ -O3 -std=c++17 Yamamura/Research/check_cheap_prime_kernel.cpp -o /tmp/cheap-kernel
/tmp/cheap-kernel 1284263
```

The checked endpoint `Yamamura.Research.CheapKernel.prime_square_discr_of_small_nonsquare_overlap`
in `CheapPrimeSquareEndpoint.lean` uses the two actual resultants
and the verified prime-square conductor-product bridge to conclude that
the discriminant of `Yamamura.truncatedLog (q^2)` is not a rational
square. It takes the two explicit analytic estimates, the exact layer
factorisations, the nonsquare total overlap at most $n^2$, and the
layer's mod-4 congruence as hypotheses. This is not `Yamamura.Result`.
