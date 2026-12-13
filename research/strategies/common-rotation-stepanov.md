# Simultaneous rotations of the truncated logarithm

Scope: [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871), with a consequence also for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870). This is a paper proof, not a Lean theorem. It applies to the actual harmonic polynomial (and also to prescribed levels after subtracting constants), allows rotations over the algebraic closure, and gives no odd-valuation existence assertion.

Let $p>n>1$ with $p$ prime, $K=\overline{\mathbf F}_p$, and $S=\{x\in\mu_n\setminus\{1\}:F_n(x)=0\}$. For distinct $a_1,\ldots,a_k\in\mu_n$, put $I=\bigcap_i a_iS$. For integers $A,B,D>0$ and $0\le C<p$, set
$
M=\binom{C+k}k,\qquad H=M(A-1)+(k-1)\binom M2.
$
If $H+M-1<n,\ D<p,\ ABM>AD+k\binom D2$, then
$
|I|\le \left\lfloor \frac{A-1+n(B-1+C)}D\right\rfloor.
$
This refines the single-logarithm exponent of [#442](https://github.com/porarrirr/yamamura-conjecture/pull/442) on genuine common-rotation subsets, rather than improving the single-set bound. Compare [#436](https://github.com/porarrirr/yamamura-conjecture/pull/436) for rotations and [#167](https://github.com/porarrirr/yamamura-conjecture/pull/167) for individual relative Cauchy support.

## Low-jet injectivity

Write $f_i=F_n(X/a_i)$, $Q=\prod_i(X-a_i)$, $Q_i=Q/(X-a_i)$. Direct differentiation gives $f_i'=(X^n-1)/(X-a_i)$. Define $E=Q\partial_X-\sum_i Q_i\partial_{Y_i}$.

Suppose a nonzero $P$ of $X$-degree $<A$ and total $Y$-degree $\le C$ vanishes after substitution $Y_i=f_i$ modulo $X^n$. Then $(E^jP)(X,\mathbf f)\equiv0\bmod X^{n-j}$ for $0\le j<M$: differentiate the preceding congruence and use
$
Q(P(X,\mathbf f))'=(EP)(X,\mathbf f)+X^n\sum_iQ_i(\partial_{Y_i}P)(X,\mathbf f).
$

Take coefficient rows on the $M$ monomials in descending graded lexicographic order over $K(X)$. The first $r\le M$ independent iterates before the first dependence span an $E$-stable space $V$, by the Leibniz rule. Row $j$ has entry degree at most $A-1+j(k-1)$, so every $r$-row minor has degree at most $H$. In the original rows take the determinant $\Delta\ne0$ of the pivot columns. Cramer's rule gives the last reduced-echelon row $U$ entries with common denominator $\Delta$ and numerator degrees at most $H$.

The leading monomial of $U$ is the smallest possible for a nonzero vector in $V$; its coefficient is 1. Thus $EU=0$: differentiating coefficients kills the leading coefficient, and differentiating in $Y$ decreases total degree. Let $h=\deg_{\mathbf Y}U$. All coefficients in the degree-$h$ part $U_h$ have derivative zero. The kernel of $\partial_X$ in $K(X)$ is $K(X^p)$, and a nonconstant rational function there has reduced numerator or denominator degree $\ge p>H$; hence these coefficients belong to $K$. If $h>0$,
$
\partial_X U_{h-1}=\sum_i\frac{\partial_{Y_i}U_h}{X-a_i}.
$
Since a rational derivative has zero simple-pole coefficient at every $a_i$, distinctness forces all $\partial_{Y_i}U_h=0$, impossible for $0<h\le C<p$. Thus $U=1$. Cramer's rule writes $\Delta$ as a polynomial linear combination of the first $r$ rows. Substitution shows $X^{n-r+1}\mid\Delta$, contradicting $\deg\Delta\le H<n-M+1$. This proves low-jet injectivity without assuming unrestricted algebraic independence in positive characteristic.

## Multiplicity estimate

Use polynomials $\Psi(X,Z,\mathbf Y)$ of separate $X,Z$-degrees $<A,<B$ and total $Y$-degree $\le C$. Substitution $Z=X^n,\mathbf Y=\mathbf f$ is injective on this space: divide by the lowest occurring power of $Z$ and apply low-jet injectivity modulo $X^n$. The derivation
$
T=XQ\partial_X+nZQ\partial_Z+X(Z-1)\sum_iQ_i\partial_{Y_i}
$
becomes $XQ\,d/dX$ after substitution and raises $X$-degree by at most $k$. The requirements $(T^j\Psi)(X,1,\mathbf0)=0$ for $0\le j<D$ impose at most $AD+k\binom D2$ homogeneous linear conditions on $ABM$ coefficients. Choose a nonzero solution. At $x\in I$, $XQ$ is nonzero ($x/a_i\ne1$ for each $i$). Triangularity gives vanishing of the first $D$ ordinary derivatives, so the multiplicity is at least $D$ by $D<p$. The degree is at most $A-1+n(B-1+C)$, proving the bound.

For fixed $k$, write $u=n^{1/(2k+1)}$. Choose $C=B=\lfloor u\rfloor,\ A=\lfloor n/(2M)\rfloor,\ D=\lfloor u^{k+1}/(4k!)\rfloor$. Then $H+M-1=n/2+o(n)$. Dividing the variable and constraint counts by $u^{2k+2}$ gives limits $1/2$ and $1/8+k/(32(k!)^2)<1/2$, respectively. The degree-to-multiplicity ratio gives
$
|I|\le (8k!+o(1))n^{(k+1)/(2k+1)}.
$

## Simultaneous conductor support

Fix $t\mid n$. For each $d>1$ dividing $n$, with $t\mid d$, whose kernel of $(\mathbf Z/d)^\times\to(\mathbf Z/(d/t))^\times$ has size $t$ and lies in $\langle p\rangle$, let $f_d=\operatorname{ord}_d(p)$ and let $b_d$ count Frobenius orbits of primitive $d$-th roots in $S$. Each orbit is stable under multiplication by $\mu_t$: mapping an exponent $u$ to $u+j(d/t)$ stays in the same kernel coset, and the kernel-size hypothesis means all $t$ such exponents are units. The union is thus in every $a_iS$ with $a_i\in\mu_t$. Distinct conductors have disjoint orbits. For any $k\le t$, the same bound holds on $\sum_d f_db_d$. In particular for a shared odd nontrivial kernel one can take $k=3$, giving $O(n^{4/7})$.

This counts contact roots, not their depth, angular value or total rational valuation. The trivial-kernel (including fully split) sector, $p\le n$, and a uniform all-site sign contradiction remain open. First formalization goal: the bounded-degree low-jet injectivity lemma. The Lean proof of this estimate has not been written.

If the nontrivial kernel can vary with the orbit, group each orbit by one prime factor of its kernel size. In odd degree every such prime is at least three. Each group has a common subgroup of rotations of order at least three, so the combined count of roots of these orbits at any fixed $p>n$ is at most $(48+o(1))\omega(n)n^{4/7}$, where $\omega(n)$ is the number of distinct prime divisors of $n$. This does not bound orbits having trivial relative kernel.


## An exact control beyond the old per-orbit scale

For $r=39367,\ s=308957303593751,\ n=(rs)^2$ in strict Q3, the checker constructs a prime $p>n$ for which $f=\operatorname{ord}_n(p)=119699430241715400234375$ and the full kernel of size $r$ for $d=n$ lies in Frobenius. The older single-set inequality $f(r+1)\le n$ and the scale check $f^3<n^2$ do not exclude this orbit. Three chosen rotations give the exact cap $58305187301499007078014<f$. Thus $p$ does **not** divide the top resultant $\operatorname{Res}(\Phi_n,LF_n)$. No claim is made about lower factors or whether $n$ is in the residual set.

For primality of $p$, the displayed exponentiation implies that the order of 5 modulo every prime divisor has full 2-part, at least $2^{140}$; all such divisors exceed $\sqrt p$. The exact kernel claim follows from the degree-$r$ reduction to $n/r$.

Run with Python 3:

```python
from math import comb, gcd

def lucas(m, g, factors):
    z = m - 1
    for ell in factors:
        while z % ell == 0:
            z //= ell
        assert gcd(pow(g, (m-1)//ell, m)-1, m) == 1
    assert z == 1 and pow(g, m-1, m) == 1

r, s = 2*3**9+1, 2*5**7*7**11+1
lucas(r, 3, [2, 3])
lucas(s, 7, [2, 5, 7])
n = (r*s)**2
h = 1 << (n.bit_length()-1)
assert 3*h <= 2*n and 4*n < 7*h
x = (9+r*r*((pow(7,2*s,s*s)-9)*pow(r*r,-1,s*s)%(s*s))) % n
L = 2**140
y = (x-1)*pow(L,-1,n) % n
p = 1+L*(y+64*n)
assert n < p < L**2 and pow(5,(p-1)//2,p) == p-1
# Every prime divisor of p has an element with order divisible by L.
f = r*3**9*5**7*7**11
assert pow(p,f,n) == 1 and all(pow(p,f//ell,n) != 1 for ell in [r,3,5,7])
assert pow(p,f//r,n//r) == 1
assert pow(p,f//r,r*s) == 1 and all(pow(p,f//r//ell,r*s) != 1 for ell in [3,5,7])
assert f*(r+1) < n and f**3 < n**2
k, u = 3, 283704
A, B, C, D = u**4//2, u, 2*u, u**4//3
M = comb(C+k,k)
H = M*(A-1)+(k-1)*comb(M,2)
assert H+M-1 < n and max(C,D) < p and A*B*M > A*D+k*comb(D,2)
cap = (A-1+n*(B-1+C))//D
assert cap == 58305187301499007078014 < f
print(n, p, f, cap)
```

## Growing rotations for large shared kernels

One can take $k=C=B$ growing with $n$. Let $k$ be maximal with $k\binom{2k}{k}\le\sqrt n/2$, and assume the common kernel has size at least $k$. Then $k=\Theta(\log n)$, and with $M=\binom{2k}{k}$ we have $kM>\sqrt n/16$ (the next $kM$ grows by a factor less than eight). Take $A=\lfloor n/(2M)\rfloor$, $D=\lfloor\sqrt n/64\rfloor$. For large $n$, $H+M-1\le n/2+kM^2/2<n$, and $ABM\ge kn/2-kM$ whereas $AD+k\binom D2\le kn/8+kn/8192$. Also $\max(C,D)<p$. The exact bound therefore gives $O(\sqrt n\log n)$ uniformly for every such large shared kernel. This does not apply to fully split contacts or bounded kernel size.

## Weighted support and a control near the residual cutoff

For a divisor $h$ of $n$ and a selected coset $x^h=c$ in $\mu_n$, put $m=n/h$ and use $Z=X^h$. The low-jet argument is unchanged with the requisite precision $h$ in place of $n$, since $f_i'$ differs from its logarithmic jet by a multiple of $X^n$. In the multiplicity argument replace $nZQ$ by $hZQ$, replace $Z-1$ by $Z^m-1$, and impose the conditions at $Z=c$. This bounds only the selected coset. Allow the weighted monomial support
$$
i<A,\quad |\beta|\le C,\quad j+m|\beta|\le T,\quad T\ge mC
$$
for $X^iZ^jY^\beta$. There are exactly $AM(T+1-mkC/(k+1))$ unknowns: the sum of $|\beta|$ over all $M$ monomials is $MkC/(k+1)$. The degree after substitution is at most $A-1+hT$. Thus if $H+M-1<h$, $D<p$, and this count exceeds $AD+k\binom D2$, the bound for the coset is $\lfloor(A-1+hT)/D\rfloor$.

The following second exact control sets $h=n$ and has square root $1{,}284{,}929$, just above the certified prefix in the research guide. It proves that $p=15{,}890{,}263{,}363{,}067$ cannot divide the top resultant: the Frobenius orbit would have size $52{,}033{,}023$, while the weighted cap is $36{,}251{,}928$. The full reduction kernel from level $n$ to level $n/163$ is contained in Frobenius by the order checks. The degree is not residual: $223^5$ is in band two and the band-two residue test at 223 is negative. The control excludes this top contact, not a witness-prime search.

```python
from math import comb, isqrt
r, s, p = 163, 7883, 15890263363067
for x in (r, s, p, 3, 7, 563):
    assert x > 1 and all(x % d for d in range(2, isqrt(x)+1))
m = r*s
n, f = m*m, 52033023
h = 1 << (n.bit_length()-1)
assert m > 1284239 and 3*h < 2*n and 4*n < 7*h and p > n
assert f == 3**4*7*163*563
assert pow(p,f,n) == 1 and all(pow(p,f//d,n) != 1 for d in (3,7,r,563))
assert pow(p,f//r,n//r) == 1
assert f*(r+1) < n and f**3 < n*n
A, C, D, T, k = 4619134, 124, 10156218, 223, 3
M = comb(C+k,k)
H = M*(A-1) + (k-1)*comb(M,2)
assert H+M-1 < n and max(C,D) < p and T >= C
assert 4*(A*D+k*comb(D,2)) < A*M*(4*(T+1)-3*C)
assert (A-1+n*T)//D == 36251928 < f
assert 2*223**5 <= n < 3*223**5
assert pow(3*(pow(2,n,223)+1),111,223) == 222
print(m, n, p, f)
```
