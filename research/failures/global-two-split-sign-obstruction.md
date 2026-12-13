# A global two-prime obstruction to a sign-only argument

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870); compare [#475](https://github.com/porarrirr/yamamura-conjecture/pull/475) (finite jets without a prescribed sparse support), [#693](https://github.com/porarrirr/yamamura-conjecture/blob/3a4d6dfd143f18127917687a2cfa876857f392be/research/strategies/harmonic-trace-reciprocity.md), [#698](https://github.com/porarrirr/yamamura-conjecture/pull/698), [#706](https://github.com/porarrirr/yamamura-conjecture/pull/706), and [#876](https://github.com/porarrirr/yamamura-conjecture/pull/876). The examples are genuine integral polynomials, not tables of local characters, but they **do not** have the prescribed harmonic derivative. Their square is a resultant against the fixed stationary polynomial, not a claimed square discriminant.

## Theorem

Let $q\ge5$ be prime, $n=q^2$ in strict Q3, $L=\operatorname{lcm}(1,\ldots,n)$, $A=LF_n$, and $G=\Phi_q\Phi_{q^2}$. For each $D=2^a q^b$ with $a\ge3,b\ge1$ and each $T\ge n$, there is a degree-$n$ integral polynomial $B$ with
$$
B\equiv A\pmod D,\qquad B(0)=L,\qquad [X^n]B=L/n,
$$
and distinct $p_1,p_2,r>T$ prime such that
$$
\operatorname{Res}(\Phi_{q^2},B)=p_1p_2,\qquad
\operatorname{Res}(\Phi_q,B)=p_1p_2r^2.
$$
Both $p_i$ split completely at level $q^2$, with one depth-one place in each layer. The prime $r$ has one depth-two place in the lower layer, none in the upper. Thus the product is exactly a square, including locally at every prime. The tame collision-sign products for $U$ and $V$ of #693 are $(-1,+1)$.

## Local construction

Put $E=\mathbf Q(\zeta_q), K=\mathbf Q(\zeta_{q^2}), N=N_{K/E}$ and choose a generator $\tau$ of $\operatorname{Gal}(E/\mathbf Q)$. Write $A_i=A(\zeta_{q^i})$, $R=A_1/N A_2$. For $\ell=2,q$ these are units. We seek local units $x_1,x_2$ in $K\otimes\mathbf Q_\ell$ and $h$ in $E\otimes\mathbf Q_\ell$ with
$$
x_1x_2=A_2,\quad (Nx_1)\tau(Nx_2)h^2=A_1. \tag{1}
$$
At $q$, the reductions of both $A_1$ and $NA_2$ equal $L/q^2$ modulo the unique prime: monomial reduction for $A_i$, and relative total ramification of degree $q$ for the norm. Use $x_1=A_2,\ x_2=1,\ h=\sqrt R$ by Hensel.

At $2$, the absolute norms of $A_i$ are each $1\bmod8$ by [#868 §5](../strategies/fixed-prime-pair-removal.md); the norm of $R$ is thus a square unit. Lift a square root to a unit $h_0$ in $E\otimes\mathbf Q_2$ using surjectivity of the norm on units of an unramified local field (one factor of the product suffices). The element $R/h_0^2$ has norm one, so write $R/h_0^2=\tau y/y$ by cyclic Hilbert 90 in the semilocal algebra. Indeed $\tau$ permutes the factors cyclically, and propagating a component around the cycle reduces exactly to Hilbert 90 for its decomposition group. All component valuations of $y$ agree because the ratio is a unit; multiplication by a rational power of 2 makes them zero. Via $E\subset K$, take
$$
x_2=y,\qquad x_1=A_2/y,\qquad h=h_0(\tau y/y)^{(1-q)/2}.
$$
Equation (1) follows using $Ny=y^q$.

## From local targets to one integral polynomial

For each target independently, choose an integral lift $t$ of the unit residues to the specified precision at 2 and $q$. In the ray class of $(t)$ choose an ideal $P$ of residue degree one using the prime ideal theorem in ray classes: primes of larger absolute degree have density zero in this count. Write $P/(t)=(c)$ with $c\equiv1$ at the modulus. Then $tc$ is an integral generator arbitrarily close to the target. Avoid all rational primes through $T$ and the previously selected primes. Let the generators be $X_1,X_2,H$, with rational norms $p_1,p_2,r$, respectively. Set
$$
B_2=X_1X_2,\qquad B_1=(NX_1)\tau(NX_2)H^2.
$$
Degree one in these Galois fields implies complete splitting. Ideal norms give the stated depths and resultants. By (1), choose precision so that each $B_i-A_i$ is divisible by $qD$.

The evaluation map $\mathbf Z[X]/G\to\mathcal O_E\times\mathcal O_K$ has cokernel $\mathbf Z[X]/(\Phi_q,\Phi_{q^2})\simeq\mathcal O_E/q\mathcal O_E$, since $\Phi_{q^2}(\zeta_q)=q$. So the tuple $((B_i-A_i)/D)_i$ lifts to $J\in\mathbf Z[X]$ of degree $\le n-2$. Take $B=A+D(J-J(0)G)$. It evaluates to $B_i$ and preserves the two endpoint coefficients.

## The two signs

Use the Hankel forms of #693 with the same $G$, for $k=2$ ($U$) and $k=1$ ($V$). Their trace descriptions depend on the stationary evaluations and do not require $B'=LG$. The two determinants are $n\operatorname{Res}(G,B)$ and $\operatorname{Res}(G,B)$, both squares. At 2, $B/A\in1+8\mathcal O$ in every unramified component, a square by Hensel, so both local trace forms are isometric to the actual ones. At the real place both forms have the same balanced signature as the actual ones since the factors are complex. The product formula with the dyadic computation of #693 therefore imposes the same two odd-prime products $(-1,+1)$.

For clarity, only $p_1,p_2$ can contribute to those odd-prime products. At $q$, $G=(X-1)^{n-1}$ after reduction, $B$ is a unit in the quotient, and the perfect form with $k=1,B=1$ identifies the radicals with the kernels of $(1-X)^{k-1}B$. The coranks are $1,0$ for $U,V$, respectively. At odd primes away from $q$ the stationary quotient is étale; the only other positive corank is at $r$, and there it is one for each form. An integral nonsingular form at an odd prime of residual corank at most one and square determinant has only even diagonal depths, hence trivial Hasse invariant. This proves the sign assertion.

This only excludes a proof using the listed summary data, even with an integral global generator and sparse collision support. It cannot exclude a proof using the exact interior harmonic coefficients or the exact derivative. The use of algebraic number theory and the sign transfer have not been formalized in Lean.

## A separate variant keeping the full upper value exactly

There is also a variant with $B(\zeta_{q^2})=A_2$, hence with **all** upper conjugates identical to the actual ones. Do not combine this assertion with the prescribed two-prime support above. Locally at 2 and $q$, the construction gave $R=(\tau y/y)h_0^2=y\tau(y)(h_0/y)^2$. Choose integral $y,h\in\mathcal O_E$ close to those local $y$ and $h_0/y$ at both places by CRT, and set $B_1=N A_2\cdot y\tau(y)h^2$. Then
$$
\operatorname{Norm}_{K/\mathbf Q}A_2\operatorname{Norm}_{E/\mathbf Q}B_1
=\bigl(\operatorname{Norm}_{K/\mathbf Q}A_2\operatorname{Norm}_{E/\mathbf Q}y\operatorname{Norm}_{E/\mathbf Q}h\bigr)^2.
$$
With sufficient precision, represent $(B_1-A_1)/(qD)$ by a polynomial $C$ of degree at most $q-2$. The integral polynomial
$$B=A+D\Phi_{q^2}\bigl(C-C(0)\Phi_q\bigr)$$
matches $B_1,A_2$ by evaluation, both endpoints and the same local congruences. The bracket has degree at most $q-1$ and constant zero; since $\Phi_{q^2}=\sum_{j=0}^{q-1}X^{jq}$, **all coefficients at multiples of $q$ are unchanged**, and for every other residue modulo $q$, the offset is constant across that residue class. Therefore pairwise coefficient differences within each residue class are unchanged too. The square and both aggregate signs still hold, with no bound on the number of collision primes in this variant. The absolute offsets between residue classes, and the exact derivative, are not preserved.
