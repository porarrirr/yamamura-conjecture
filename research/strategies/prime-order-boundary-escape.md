# Effective residue-order boundary strips excluding the upper prime-square packet

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7623334799)), #623/#644 and #570. This is a uniform exclusion of a source of **actual conductor cancellation**, not another finite degree check. It starts from the genuine degree \(n=q^2\), \(q\) odd prime, and the two actual factors
\[
 U=\operatorname{Res}(\Phi_q,L_nF_n),\qquad V=\operatorname{Res}(\Phi_{q^2},L_nF_n).
\]
At any prime in the strips below the normalized upper packet is a unit, so an odd valuation of the lower packet survives in the whole discriminant. Existence of such a lower witness for every prescribed \(q\) remains open.

## Lifting is necessary for upper support

Let \(p\ne q\) be prime, \(f=\operatorname{ord}_q(p)\). If the order modulo \(q^2\) jumps from \(f\) to \(qf\), then the normalized upper packet is a unit.

For \(p\le n\), after normalizing by the highest power \(p^e\le n\), the harmonic factor has degree \(b'<p\) where \(b'=\lfloor n/p^e\rfloor\); also \(b'<q\), since \(p\le q\) gives this immediately and \(p>q\) implies \(e=1\). The reduction is its \(p^e\)-th power, and a primitive \(q^2\)-th root has residue degree \(qf\), too high. No denominators outside the normalized polynomial are being reduced.

For \(p>n\), the same implication is the prime-square case of #623. To see it directly, take a primitive \(q^2\)-th root \(\alpha\), \(y=\alpha^q\). The relative degree over \(\mathbb F_p(y)\) is \(q\), so if the actual \(F_n(\alpha)\) were zero, all \(q-1\) nonconstant fibre coordinates
\(\sum_{j=0}^{q-1}y^j/(qj+r)\), \(1\le r<q\), would vanish. Clear their denominators to get the polynomial
\(\sum_j y^j\prod_{h\ne j}(T+qh)\). Its top coefficient is zero, so the \(q-1\) distinct roots force it to be identically zero. At \(T=-qj\) its value is nonzero, since \(p>q^2\). This is a contradiction. Below degree “unit” refers to the polynomial normalized by \(p^e\); the degree \(\varphi(q^2)\) is even, so omitting the discarded scalar does not affect the parity claim.

## Uniform exclusion with a growing denominator

Fix a residue order \(f>2\), let \(2d=\varphi(f)\), and let \(\ell_0\) be its smallest prime divisor. Write a rational edge as \(a/B\), \((a,B)=1\), \(B>0\), \(q\nmid B\), and put \(x=Bp-aq^2\). If the order does **not** jump, then
\[
 q^2\mid C_f(x,B),\qquad C_f(X,Y)=Y^{2d}\Phi_f(X/Y).
\]
Indeed the order of \(p\) mod \(q\) is exactly \(f\), so no proper cyclotomic divisor in \(p^f-1\) is divisible by \(q\); and \(x\equiv Bp\bmod q^2\). Also \((x,B)=1\). Every prime divisor \(u\) of \(C_f(x,B)\) is either a prime divisor of \(f\), or is \(1\bmod f\): it cannot divide \(B\), and in characteristic \(u\nmid f\) all factors of \(T^f-1\) are separable and pairwise coprime. Thus any cofactor greater than one has size at least \(\ell_0\).

**Polynomial square gap.** There is an explicit integer \(A_f\) such that \(C_f(x,B)\) is not an integer square whenever \(|x|>A_f B^{d+1}\). Construct the unique monic polynomial \(R\in\mathbb Q[T]\) of degree \(d\) for which \(E=\Phi_f-R^2\) has degree \(r<d\), by cancelling descending coefficients. \(E\ne0\), since \(\Phi_f\) is squarefree. Let \(D\) bound the denominator of \(R\), let \(M=\sum_i|[T^i]E|\), and \(e_0\) be the leading coefficient of \(E\). One can take an integer at least
\[
 \max(4,\ 2\sum_{i<d}|[T^i]R|,\ 2MD,\ 2+M/|e_0|).
\]
For \(|x|>A_f B^{d+1}\) we have \(E(x/B)\ne0\) by the usual coefficient root bound and \(|B^dR(x/B)|\ge |x|^d/2\). The distance between \(\sqrt{C_f(x,B)}\) and \(|B^dR(x/B)|\) is consequently positive and at most \(2M B^{d+1}/|x|<1/D\). The latter rational lies on the grid \((1/D)\mathbb Z\), contradicting an integer square. A useful refinement uses \(\Phi_f(T)=\Phi_g(T^t)\) with \(g=\operatorname{rad} f,\ t=f/g\): apply the same test at \((x^t,B^t)\), so the power of \(B\) in the square-gap threshold drops from \(d+1\) to \(\varphi(g)/2+1\), with any constant at least \(A_g^{1/t}\).

**Consequence.** Assume \(q^{1/d}>B+A_f B^{d+1}\) (or its radical-compressed version). Since all roots of \(\Phi_f\) lie on the unit circle and none is real, \(0<C_f(x,B)\le(|x|+B)^{2d}\). If the order does not jump the norm is at least \(q^2\); hence \(|x|>A_f B^{d+1}\). The quotient by \(q^2\) cannot be 1 by the square gap, so it is at least \(\ell_0\). Therefore
\[
 \boxed{\ |Bp-aq^2|+B<(\ell_0 q^2)^{1/\varphi(f)}
    \quad\Longrightarrow\quad
    \operatorname{ord}_{q^2}(p)=q f \quad\Longrightarrow\quad V\text{ is a normalized }p\text{-unit}.\ }
\]
This works with denominators \(B\) growing as a power of \(q\), rather than fixing a harmonic band. In the odd-\(f\) sectors relevant to odd valuation it forbids upper/lower cancellation in these explicit strips. It neither handles all residue orders simultaneously without bounds on \(f\), nor produces a prime or an odd lower valuation.

## Sharper cubic region and a genuine arithmetic edge

For \(f=3\), if \(3B^2<4q-1\) the equation \(x^2+Bx+B^2=q^2\) is already impossible: \((2x+B)^2=4q^2-3B^2\) would fall strictly between consecutive squares. The norm is odd for a primitive pair, so the quotient cannot be 2 either. This gives the sharper exact strip
\[
 3B^2<4q-1,\qquad (2x+B)^2+3B^2<12q^2 .
\]
For example at \(B=a=1\) it excludes order-three upper support within distance about \(\sqrt{3}\,q\) of \(q^2\). A genuinely strict-Q3 boundary control is \(q=2521\), \(p=6359807=q^2+4366\); both are primes and \(\Phi_3(4366)=3q^2\). The order therefore does not jump there. This shows the first admissible cofactor really occurs, **not** that the actual upper norm vanishes at that probe. It comes from the Pell recurrence for \(X^2-12q^2=-3\).

Replay:

    python3 Yamamura/Research/check_prime_order_boundary.py
    python3 scripts/verify.py

Exact data: 69,628 primitive cubic offsets, 266 growing-denominator order-lift controls, 192 explicit polynomial square-gap controls plus general cyclotomic approximation checks, and the two Pell boundary examples. The kernel checks the cubic congruence, square gap and odd cofactor exclusion. The general cyclotomic square-gap proof, the local-field link, and the universal prime-selection gap are separate.
