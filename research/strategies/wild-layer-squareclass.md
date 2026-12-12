# Exact squareclasses and trace reduction on every wild layer

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7640731691)), #700, #704. Exploration for the fixed constant-one target. This removes the depth restriction on determinant valuations, squareclasses, and Hasse signs at odd primes that divide the degree.

Write $n=mp^s$, $p\nmid m$, $p$ odd, $s\ge1$, $h=\lfloor\log_p n\rfloor$, and $A=p^h F_n$. For a tame $m$-th root $y$, let $K=\mathbf Q_p(y)$ (unramified of degree $f$) and $d=v_p(A(y))$. For $1\le k\le s$ take $t$ primitive of order $p^k$ and put
$$
 e_k=p^{k-1}(p-1),\qquad W_k=h+s-2k+2-\mathbf 1_{y=1}.
$$
On this layer:

* If $d\le W_k$, $A(yt)/A(y)$ has residue one. The rational norm has valuation $fe_k d$ and is a square.
* If $d>W_k$, $v_p(A(yt))=W_k+r/(p-1)$. The rational norm has valuation $f(e_k W_k+p^{k-1}r)$, with unit part $1\bmod p$ and squareclass $p^{fr}$.

Here $r=1$ at $y=1$. Otherwise put $Y=\overline y^{p^{k-1}}\ne1$ and $H=\sum_{b=1}^{p-1}Y^b/b$. Then $r=1$ if $H\ne0$, $r=2$ if $H=0$ and $Y\notin\mathbf F_p$, and $r=3$ otherwise. For $p=3$, $H=Y(1-Y)\ne0$. Thus $1\le r<p-1$. As $Y$ is a Frobenius conjugate of $\overline y$, $r$ is constant across layers of a tame orbit.

At $k=0$ take $N_{K/\mathbf Q_p}(A(y))$, omitting this term for $y=1$ as required by $S_n=(X^n-1)/(X-1)$. Multiplication over the tame orbits gives the full rational squareclass of the critical resultant. For odd-square $n$, the leading-coefficient factor $n$ in the discriminant formula and the discriminant sign are squares. Clearing denominators by $p^h$ or by $\operatorname{lcm}(1,\ldots,n)$ also multiplies this resultant by a square because $\deg S_n=n-1$ is even.

## Coefficients from twisted additive moments

Terms with $v_p(j)\ge k$ are constant in $t$. For a band $v_p(j)=v<k$, write $j=p^v i$, $i=b+Pr$, $P=p^{k-v}$, $1\le b<P$, $p\nmid b$, and $0\le r<L=mp^{s-k}$. Set $Z=y^{p^k}$. The contribution of $b$ to $A(yt)-A(y)$ is
$$
 p^{h-v}y^{p^vb}(t^{p^vb}-1)
 \sum_{r=0}^{L-1}\frac{Z^r}{b+Pr}.
$$
For $y\ne1$, $Z-1$ is a unit and $Z^L=1$. The zeroth moment is zero; for $\ell\ge1$ every $S_\ell=\sum_{r<L}Z^r r^\ell$ is divisible by $L$ in the unramified integers, and $S_1=L/(Z-1)$. Indeed
$$
 (Z-1)S_\ell=L^\ell-Z\sum_{r<L}Z^r((r+1)^\ell-r^\ell)
$$
gives this by induction (the last polynomial has smaller degree). The convergent geometric expansion of the inverse denominator gives
$$
 \sum_{r<L}\frac{Z^r}{b+Pr}
 \equiv -\frac{PL}{b^2(Z-1)}\pmod{p^{s-k+2(k-v)}}.
$$
The coefficient bound $h+s-2v$ increases by two for every band below $v=k-1$. At $v=k-1$ after division by $p^{W_k}$ the reduction is therefore $-m/(\overline Z-1)$ times
$Q(T)=\sum_{b=1}^{p-1}Y^b(T^b-1)/b^2$, where $T=t^{p^{k-1}}$.

For $y=1$ use the untwisted moment bound $v_p(S_\ell)\ge s-k-\lfloor\log_p(\ell+1)\rfloor$. Expand $r^\ell$ integrally in the binomial polynomials $\binom ri$, use $\sum_{r<L}\binom ri=\binom L{i+1}$ and $(i+1)\binom L{i+1}=L\binom{L-1}i$. For every $\ell\ge1$, $\ell-\lfloor\log_p(\ell+1)\rfloor\ge1$ since $p\ge3$. The inverse sum is $L/b\bmod p^{s-k+1}$. Now the lower bands have coefficient bound $h-v+s-k$; the first band gives $m Q(T)$ at the claimed threshold, with $Q(T)=\sum_{b=1}^{p-1}(T^b-1)/b$.

## Angular order, norm, and trace transfer

The first derivative of the identity $Q$ at $1$ is $-1$. For nonidentity $Y$, the first derivative is $H$. When that vanishes the second is $(Y^p-Y)/(Y-1)$. When both vanish the third is $-Y/(Y-1)$, by differentiating $\sum_{b=1}^{p-1}Y^b=(Y^p-Y)/(Y-1)$ as a polynomial in $Y$. The relevant factorials are units (the $p=3$ case was separated). This gives the stated $r$. In each case $Q(1)=0$, and the coefficient error is divisible by an additional $p$. Since $v_p(T-1)=1/(p-1)$, the first angular term has strictly smaller valuation than that error. If the tame value has valuation at most $W_k$, it instead leads.

In the angular case $A(yt)$ is $p^{W_k}c(T-1)^r$ times an element of residue one. The unramified unit $c$ lifts the leading coefficient, with the multiplier shown above. The norm of $T-1$ over $K$ is $p^{p^{k-1}}$: use $\Phi_p(1)=p$ with even degree $p-1$ and the relative degree $p^{k-1}$ above $K(T)$. The norm of $c$ has residue one because the unramified norm of its residue is in $\mathbf F_p^\times$ and is raised to $e_k$. Norms of residue-one units are residue one, hence squares at odd $p$. The scalar case follows the same argument with $A(y)$ and no $T-1$. The wild field has relative degree $e_k$ because $K$ is unramified and the cyclotomic extension is totally ramified.

For both Hasse signs the weight on layer $k$ is square-equivalent to an explicit weight in $E_1=K(T)$. The first representative is $\lambda=A(y)$ (scalar) or $p^{W_k}c(T-1)^r$ (angular). For the second multiply $\lambda$ by $1-y$ if $y\ne1$ and by $1-T$ if $y=1$. At nonidentity this follows from the residue-one quotient $(1-yt)/(1-y)$. At identity put $u=1-t$ and $P=p^{k-1}$: the ratio $(1-T)/u^P$ has residue one, since the lower binomial coefficients of $1-(1-u)^P$ are divisible by $p$ and $v_p(u^P)=1/(p-1)<1$. As $P$ is odd, $1-t$ and $1-T$ have the same class.

In the relative power basis $1,t,\ldots,t^{P-1}$ the trace with an $E_1$-weight $\lambda$ has one line of coefficient $P\lambda$ and $(P-1)/2$ hyperbolic planes (the trace of $t^j$ vanishes unless $P\mid j$, so complementary positive indices pair). Transfer to $\mathbf Q_p$ removes $f(p-1)(P-1)/2$ hyperbolic planes, an even number. Their determinant is a square and their Hasse sign is one at odd $p$. Thus one may use the $E_1/\mathbf Q_p$ trace of weight $P\lambda$ on each layer, for both signs and determinants. The $k=0$ forms are unchanged. Orthogonally sum the results with the usual cross-determinant Hilbert symbols, rather than just multiplying Hasse signs. If using $L_0F_n$ for $L_0=\operatorname{lcm}(1,\ldots,n)$, insert the unit $L_0/p^h$ into all weights; this distinction can matter for the signs when the determinant valuation is odd.

In fact the remaining $E_1$ trace is purely tame-field linear algebra. Put $e=p-1$ and choose a uniformizer $\pi$ of $E_1$ such that $\pi^e=-p$ and $\pi/(T-1)$ has residue one. This follows by dividing the cyclotomic equation by $-p$: $(T-1)^e/(-p)$ has residue one and has an $e$-th root by Hensel since $p\nmid e$. Reduce the angular exponent mod 2 (and at identity use $1-T=-(T-1)$, which adds one to the exponent and multiplies the coefficient by $-1$). The reduced weight is $b\pi^\epsilon$ for $b\in K^\times$, $\epsilon\in\{0,1\}$, including the factor $P$.

* For $\epsilon=1$, the relative trace over $K$ is $e/2$ hyperbolic planes: the only nonzero basis pairings occur at $i+j=e-1$.
* For $\epsilon=0$, it is the two lines of coefficients $eb$ and $-peb$, and $(e-2)/2$ hyperbolic planes: the two fixed indices are $0$ and $e/2$.

Transfer each line by the ordinary trace $K/\mathbf Q_p$, and retain the indicated plane counts times $f$ (these new counts need not be even). This computes the entire Hasse pair using at most two unramified trace lines per wild layer. It also gives a short criterion for norm parity: if exactly $\ell$ of the $s$ wild layers of an orbit are scalar, the parity is $f(d+r(s-\ell))$ at a nonidentity orbit, and $s-\ell$ at identity.

## Exact controls and remaining obligation

* At $n=10285$, $p=11$, the actual tame root reducing to $3$ has depth 3. The threshold in #704 is 2; the new scalar threshold is 3, and the exact top norm valuation is 330.
* At $n=847$, $p=11$, the actual identity depth is 4. Both wild layers are angular; exact norm valuations are 31 and 121, not the values from a stationary scalar. Neither of these two degrees is an odd square.
* Actual strict-Q3 checks at $111^2,p=37$, $465^2,p=31$, and $117^2,p=3$ agree on every wild layer with the known shallow calculations. Artificial depth controls over split and quadratic tame fields isolate all angular orders 1, 2, and 3; these are not statements about the depths of the actual polynomial.

Replay the exact checker with Python 3.12.16 and Python-FLINT 0.9.0: 16 integer cyclotomic resultants, 318 direct modular moment comparisons, and 10 exact full-vs-reduced Hasse/determinant comparisons (each also checked against the tame-line model). Lean verifies twisted telescoping, the first two moment identities and all-moment vanishing modulo the interval length, band separation, the angular valuation parity, and the number of transferred planes; the local-field and trace arguments are the paper proof above.

**Open:** a pointwise global noncancellation proof. For instance at a prime-square degree $n=p^2$ there is no nonidentity tame orbit at the degree prime, and $A(1)$ has depth zero, so this place cannot by itself certify nonsquareness. Complete evaluation of the wild places does not supply a universal prime selector.
