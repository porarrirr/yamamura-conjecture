# A cubic Jacobi-sum obstruction at $p=6q^2+1$

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870). This is a paper proof in a restricted sector, not a Lean theorem or a uniform residual-degree result.

## Statement

Let $q=2r+1\ge11$ with $q,r$ prime, $n=q^2$ in the strict third dyadic quarter, and $p=6n+1$ prime. Let $L=\operatorname{lcm}(1,\dots,n)$, $A=LF_n$ with its actual constant term, and $K=\mathbf Q(\zeta_n)$. At a completely split prime, index places by primitive residues $z$; an inverse pair $\{z,z^{-1}\}$ is odd when the sum of the two depths of $A(\zeta_n)$ is odd.

If there is exactly one odd inverse pair at $p$, then at least one **different** completely split prime $\ell\equiv1\bmod n$ has an odd inverse pair. In fact, its projected quadratic-character word is nonzero. No assumption on lower-layer contacts is needed.

## Remove the nonsplit words

For an upper prime ideal $P$, write $d_P=v_P(A(\zeta_n))$ and $z_P$ for the residue of $\zeta_n$. Fix the lower exponent and combine equation (3) of [#805 §1](https://github.com/porarrirr/yamamura-conjecture/blob/1bcf230427f27463f0dd3a8ba6f47e05c28eda00/research/strategies/odd-square-smith-reciprocity.md) at upper exponents $u,2u$. The resulting formula, also used before folding in [#876](https://github.com/porarrirr/yamamura-conjecture/pull/876), is
$
\prod_P \chi_P(1+z_P^u)^{d_P}=1
$
for each $u\in(\mathbf Z/n)^\times$, with multiplicative quadratic signs. The exceptional primes $2,q$ do not divide the upper value (monomial reduction). Choose $b$ of order $r$ modulo $n$ and multiply the formulas for $u,bu$.

For $f=\operatorname{ord}_n(\ell)$ even, the halfway Frobenius inverts $t=z_P^u$. Write $1+t=w(w+w^{-1})$ with $w^2=t$ in the odd-order root group. The first factor is a square, the second is a nonzero element of the index-two subfield and hence a square in the full residue field. If $r\mid f$, the multiplier $b$ is a Frobenius power, and its two factors cancel. Apart from the split case this leaves $f=q$. Such a prime has $\ell\equiv1\bmod q$, so $\ell>q$. If $\ell<n$, the reduction of $A$ is a nonzero polynomial in $X^\ell$ of degree $\lfloor n/\ell\rfloor<q$ in that variable; it cannot vanish on a primitive root of degree $q$. If $\ell>n$, put $x=z_P^q$. The minimal polynomial is $Z^q-x$; $F_n(z_P)=0$ would force $\sum_{j=0}^{q-1}x^j/(qj+s)=0$ for $s=1,\dots,q-1$. Clearing denominators in $s$ gives a polynomial of degree $\le q-2$ since $\sum x^j=0$, and its value at zero is $\prod_{j=1}^{q-1}qj\ne0$. This is impossible. Cf. [#866 §3](https://github.com/porarrirr/yamamura-conjecture/blob/02b3fdbc9a6e4403a651b199ea996d4b084fe82d/research/strategies/fixed-prime-alignment.md).

For split primes $\chi(1+t^{-1})=\chi(1+t)$, as $t$ has odd order. Thus if all other split primes have zero projected word, the single pair at $p$ forces $\chi_p(1+y)=\chi_p(1+y^b)$ on every primitive $y$.

## Exclude that invariance

The subgroup $\langle b,-1\rangle$ has order $q-1$ and maps bijectively modulo $q$. The signs would be constant on each of its $q$ orbits of primitive roots, with signs $\epsilon_i$. The $q$-power map sends each orbit bijectively to $\mu_q\setminus\{1\}$. At such an $x$, use $\prod_{y^q=x}(1+y)=1+x$: its sign is $\prod_i\epsilon_i$. Therefore, writing $S=\sum_{y\in\mu_n}\chi_p(1+y)$,
$
S=1+(q-1)(\sum_i\epsilon_i+\prod_i\epsilon_i)\equiv1\pmod{4(q-1)}.
$
Here $\chi_p(2)=1$ since $p\equiv7\bmod8$, and if $h$ signs are negative the parenthesis is $q-2h+(-1)^h\equiv0\bmod4$ because $q\equiv3\bmod4$.

Inversion gives $\sum_{y\in\mu_n}\chi_p(1-y)=0$, as $\chi_p(-1)=-1$. Thus $S$ is the sum of $\chi_p(1-x)$ over nonzero cubes, since they are $\mu_n\cup-\mu_n$. With $\rho$ an order-three character extended by zero, put $J=\sum_x\rho(x)\chi_p(1-x)$. The cube indicator gives $3S+1=J+\overline J$. The Jacobi identity $J\overline J=p$ follows by setting $x=ty$ in the double sum: the inner sum over $y\ne0$ of $\chi((1-ty)(1-y))$ is $p-2$ at $t=1$, and $-\chi(t)-1$ otherwise for $t\ne0$, by the fractional-linear change $(1-ty)/(1-y)$. Both $\rho$ and $\rho\chi$ are nontrivial.

Hence $|3S+1|\le2\sqrt p$. If $S\ne1$, the congruence implies $|3S+1|\ge12(q-1)-4>2\sqrt p$. So $J+\overline J=4$. But $J=a+c\omega\in\mathbf Z[\omega]$, with $\omega$ primitive cubic, implies $4p=16+3c^2$. Reducing modulo $q$ gives $c^2\equiv-4\bmod q$, impossible.

## Scope and controls

Exact finite-field checks gave $S=-15$ at $(q,p)=(11,727)$ (outside the strict third quarter) and $S=-47$ at $(59,20887)$ (inside it), both violating the invariance congruence. In both tests there were no zeros of the actual $F_n$ among the $n$-th roots, so neither is an example of the theorem's contact hypothesis.

The argument forces a second split contribution **if the stated seed exists**. The second prime can have an even number of odd inverse pairs or cancel against the lower conductor. The result neither proves a surviving rational odd valuation nor excludes multiple local-square cancellations satisfying both signs for arbitrary $q$. Lean formalization not run.

## More than one odd pair

The same argument extends to certain multiple-contact patterns. Let $G=(\mathbf Z/q^2)^\times/\{\pm1\}\simeq C_r\times C_q$ with generators $b,c$. At each split prime $\ell$, choose a primitive $z_\ell$. Set $C_\ell(i,j)$ to the quadratic-character bit of $1+z_\ell^{b^ic^j}$ and $B_\ell(i,j)=C_\ell(i,j)+C_\ell(i+1,j)$. Write $D_\ell(X,Y)=\sum_{i,j} d_\ell(i,j)X^iY^j$ for the actual upper odd-pair profile. The product identity above is
$$\sum_{\ell\text{ split}}D_\ell(T_1,T_2)B_\ell=0$$
where $T_1,T_2$ shift the arguments forward. Indeed, $u=b^sc^t$ sends $(i,j)$ to $(i+s,j+t)$. If $p$ were the only possible nonzero summand, $D_p(T_1,T_2)B_p=0$. The Jacobi sum above proves $B_p\ne0$ regardless of the contacts. By diagonalization over $\overline{\mathbf F}_2$ on $(s,t)\mapsto\alpha^s\beta^t$, some mode of $B_p$ has $\operatorname{ord}(\alpha)=r,\ \beta^q=1$, and satisfies $D_p(\alpha,\beta)=0$.

* If there are exactly two odd pairs in **different** parents, the two monomials have different $i$ modulo $r$. They cannot cancel in any such mode: equality would identify an element of $\mu_r\setminus\{1\}$ with an element of $\mu_q$. Hence another split prime has nonzero projected word.
* Let $w$ be the number of odd pairs and put $h=(r-1)/\operatorname{ord}_r(2)$. If $w$ is odd and $D_p(\alpha,1)=0$, then $w^h\ge r$: choose representatives $a_i$ of $(\mathbf Z/r)^\times/\langle2\rangle$ and multiply $D_p(X^{a_i},1)$. The product vanishes at every nonidentity $r$-th root by Frobenius and equals 1 at 1. Thus the product modulo $X^r-1$ is $1+\cdots+X^{r-1}$, whereas its support has size at most $w^h$.
* If $D_p(\alpha,1)\ne0$, then $\beta\ne1$. For $g(Y)=D_p(\alpha,Y)$, Frobenius $2^{r-1}$ fixes $\alpha$ and has order $r$ modulo $q$, since $\operatorname{ord}_q(2)\in\{r,2r\}$. Thus $g$ vanishes on $\beta^s$ for $s$ a nonzero quadratic residue modulo $q$. Since $-1$ is a nonresidue, evaluation shows that modulo $Y^q-1$, $g(Y)g(Y^{-1})=g(1)^2(1+\cdots+Y^{q-1})$. Its support lies among the differences of at most $w$ indices, so $w(w-1)+1\ge q$.

In particular, if $w$ is odd with $w^h<r$ and $w(w-1)+1<q$, another split prime must contribute. If $\gcd(D_p(X,1),\Phi_r)=1$, the latter numerical bound alone suffices without the oddness hypothesis. At $q=59$ the odd weights $1,3,5,7$ are covered; the exact finite test happens to give no real seed at $p=20887$. None of these conditions guarantees the noncancellation of the *rational* norm.

### A four-sign certificate for every two-point pattern

If $\chi_p((1+z)(1+z^b)(1+z^c)(1+z^{bc}))=-1$ at one primitive $z$, then $(1+T_2)B_p\ne0$. Hence an occupied Fourier mode has both coordinates nontrivial. A two-term mask at two distinct positions cannot vanish in this mode: equality forces both exponent differences to vanish modulo their respective coprime orders $r,q$. This replaces the distinct-parent assumption in cases where the four-sign check passes. The following standard-library checker verifies this at $q=59$ and $1296059$ in strict Q3, and $q=11$ as an arithmetic control outside the quarter. It does not assume or establish actual contacts. In particular $1296059$ is not a residual root, as a second-band witness is available at 227.

```python
from math import isqrt
def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))
for q in (11, 59, 1296059):
    r, n = (q-1)//2, q*q
    p = 6*n+1
    assert all(map(prime, (q, r, p)))
    z, b, c = 64, pow(4, q, n), 1+q
    assert pow(z, n, p) == 1 and pow(z, q, p) != 1
    assert pow(b, r, n) == 1 and b != 1
    assert pow(c, q, n) == 1 and c != 1
    a = 1
    for u in (1,b,c,b*c % n):
        a = a*(1 + pow(z,u,p)) % p
    assert pow(a,(p-1)//2,p) == p-1
    print(q, b, p)
```

### A mixed-mode bound that includes even weights

At an occupied mixed mode, if the local word cancels by itself, write $g(Y)=D(\alpha,Y)=\sum_j a_jY^j$ as above. Its evaluations at $\beta^s$ are zero for square $s\ne0$. If $g\ne0$ and $g(1)\ne0$ we already have $q\le w(w-1)+1$. If instead $g(1)=0$, shift indices so $a_0\ne0$ and put $h(Y)=\sum_{j\ne0}a_{-1/j}Y^j$, with indices modulo $q$. Then $h(1)=a_0\ne0$ and its weight is at most $w-1$. Fourier inversion in characteristic two gives $a_x=\sum_{t\ \mathrm{nonsquare}}g(\beta^t)\beta^{-tx}$; thus for square $s\ne0$,
$$
h(\beta^s)=\sum_{t\ \mathrm{nonsquare}}g(\beta^t)\sum_{j\ne0}\beta^{t/j+sj}=0.
$$
For each inner sum the fixed-point-free involution $j\mapsto t/(sj)$ gives equal terms in pairs. The same difference-support argument for $h$ gives $q\le(w-1)(w-2)+1$.

Consequently, when $w(w-1)+1<q$, cancellation at a mixed mode requires the entire polynomial $D(\alpha,Y)$ to vanish identically. If 2 is primitive modulo $r$ and $0<w<r$, at least one nonzero column of $D$ has support a nonempty proper subset of $\mathbf Z/r$ and therefore cannot vanish at $\alpha$ (the minimal polynomial is $\Phi_r$). With the four-sign certificate this forces a different split contributor for **every** weight $1\le w\le 8$ at $q=59$, and $1\le w\le1138$ at $q=1296059$. The exact primitivity checks use the factors $\{2,7\}$ of $r-1$ and the residues $(28,16)$ in the first case, and $\{2,162007\}$ and $(648028,16)$ in the second. There is still no assertion that an actual seed exists, or that the forced contribution is a rational odd valuation.
