# Actual cubic-sibling collisions with opposite angular squareclasses

Refs [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) and [#693](https://github.com/porarrirr/yamamura-conjecture/pull/693). This is an actual harmonic example, not a coefficient perturbation. It does not assert that the rational degree is residual or that all local sites are squares.

At $p=439$ there are infinitely many odd squares in strict Q3 in each of the following two families. The only two singular stationary roots at this prime are $35$ (order $219$) and $126$ (order $73$), with the same cube, both of normalized depth 1. Yet the local squareclass of the conductor product flips with the second leading base-$p$ digit:

| second band digit | divided units | regular product | angular unit | local square | two trace-form signs |
| --- | --- | --- | --- | --- | --- |
| $6146$ | $49,205$ | $175$ | $119$ | no | $(+,-)$ |
| $6147$ | $85,241$ | $175$ | $1$ | yes | $(-,+)$ |

The signs are the two local signs of #693 at this prime, not their aggregate over all primes. The $6146$ family does give nonsquareness of the rational full product by this one prime; the $6147$ family has no such implication.

## Local calculation and persistence

Put $n=m^2$, $a=\lfloor\log_p n\rfloor$, and take $cp^{a-1}\le n<(c+1)p^{a-1}$ for $c\in\{6146,6147\}$. Then $\lfloor n/p^a\rfloor=14$. Reducing $p^aF_n$ modulo $p$ at stationary roots is evaluation of $XH(X)$ at the Frobenius power, where $H=\sum_{j=1}^{14}X^{j-1}/j$ modulo $p$; this permutes the roots. For stationary roots in $\mathbf F_p$ lift by $[x]=x^p\bmod p^2$. Only indices $jp^a$ and indices $jp^{a-1}$ with $p\nmid j$ contribute modulo $p^2$, giving the jets in the checker. Let $D=(X-1)(X-35)(X-126)$. The product on the regular roots is the resultant of $(X^n-1)/D$ with $H$, divided by $35\cdot126$ for the contribution of the monomial. Reduce the modular power before division by $D$; on taking the resultant with $H$, restore the leading-coefficient factor recorded by the checker. The two depth-one lines in the trace forms give first sign $\chi(-uv)$ for divided units $u,v$, and sign ratio $\chi((1-35)(1-126))$; regular lines are unimodular and their interactions with two odd depths cancel. Replacing $p^aF_n$ by the integral cleared polynomial multiplies the full product by a unit square and scales the two units by the same factor.

Fix $m\equiv15110343\bmod 439(439^6-1)$. The checker verifies that $H$ divides $X^{439^6}-X$, has no zero root and detects exactly the two contact roots. The reduction of $X^n$ modulo $DH$ is constant throughout this progression: all its nonzero roots have orders dividing $439^6-1$, and all multiplicities are at most two, so $X^{439(439^6-1)}=1\bmod DH$. The leading-coefficient power is also constant. This preserves the regular product and the set of contacts. The depth and angular units only depend on $c$ as above.

For a fixed $c$, the irrational rotation by $\log_2(439)$ places infinitely many of the whole intervals $[cp^{a-1},(c+1)p^{a-1})$ strictly inside a third dyadic quarter: it suffices for the lower endpoint's fractional binary logarithm to lie between $\log_2(3/2)$ and $\log_2(7/4)-\log_2((c+1)/c)$. The square-root intervals have lengths tending to infinity and therefore contain members of the specified progression. That progression is even-modulus with odd base point, so these roots are odd.

The exact replay uses Python with SymPy 1.14.0, checks two actual Q3 degrees, and computes both local signs. No Lean verification of this argument was run.

```python
from sympy import Poly, symbols
from math import gcd

p, m0 = 439, 15110343
X = symbols("X")
P = lambda x: Poly(x, X, modulus=p)
H = P(sum(pow(j,-1,p)*X**(j-1) for j in range(1,15)))
D = P((X-1)*(X-35)*(X-126))
def xp(n,F):
    x, y = P(X), P(1)
    while n:
        if n&1:
            y = (x*y)%F
        n//=2
        x = (x*x)%F
    return y

def jet(x,c):
    x1=pow(x,p,p*p)
    z=sum(pow(x1,j,p*p)*pow(j,-1,p*p) for j in range(1,15))
    z+=p*sum(pow(x,j,p)*pow(j,-1,p) for j in range(1,c+1) if j%p)
    assert z%p==0
    return z//p%p

assert all(p%i for i in range(2,21))
assert 35**3%p==126**3%p and xp(p**6,H)==P(X)
for x,d in [(35,219),(126,73)]:
    assert pow(x,d,p)==1 and all(pow(x,j,p)!=1 for j in range(1,d))
for m,a,c,expected in (
    (47476313193914367666558903,19,6146,(49,205,119,438,1,438)),
    (m0,5,6147,(85,241,1,1,438,438)),
):
    n=m*m
    assert m%(p*(p**6-1))==m0 and gcd(n,p)==1 and m%219==0
    M=1<<(n.bit_length()-1)
    assert 3*M<2*n and 4*n<7*M
    assert n//p**a==14 and n//p**(a-1)==c
    y=xp(n,D*H)-P(1)
    assert y%D==P(0) and H.gcd(y)==P((X-35)*(X-126))
    R=y.exquo(D)
    T=int(H.resultant(R))*pow(int(H.LC()),n-3-R.degree(),p)*pow(35*126,-1,p)%p
    assert T==175
    u,v=jet(35,c),jet(126,c)
    observed=(u,v,T*u*v%p,pow(T*u*v,219,p),pow(-u*v,219,p),pow((1-35)*(1-126),219,p))
    assert observed==expected
    print(m,n,a,c,observed)
```

## A uniform exclusion when the leading band is small

Let $b\ge2$, $L_b=\operatorname{lcm}(1,\ldots,b)$, $h=L_b\sum_{k=1}^b X^{k-1}/k$, $d=b-1$, and $A=L_b/b$. For odd $r>1$ the integer
$$
T_r=\left|A^{(r-1)(d-1)}\prod_{i<j}\frac{\alpha_i^r-\alpha_j^r}{\alpha_i-\alpha_j}\right|
$$
is nonzero, with $\alpha_i$ the roots of $h$. The quotient in each factor is a polynomial, evaluated as such even if roots coincide. It is symmetric with degree at most $(r-1)(d-1)$ in each variable; the fundamental theorem on symmetric polynomials with that individual degree bound clears the denominators by the displayed power of $A$. With $p>b$, if two distinct roots of $h$ modulo $p$ have the same $r$-th power, reduction in a splitting field gives $p\mid T_r$. Moreover all complex $|\alpha_i|>1$ by the coefficient-ratio bound of Eneström–Kakeya, so
$$
T_r\le r^{d(d-1)/2} L_b^{(r-1)(d-1)}
$$
using $\prod|\alpha_i|=L_b/A$. In particular $p>T_r$ is sufficient to exclude the contact. The bound on the right gives a uniform logarithmic-size cutoff, not an exclusion of all split contacts.

Here is the nonvanishing argument in characteristic zero. If distinct roots were related by an odd-order root of unity $\alpha'=\eta\alpha$, consider any 2-adic embedding. For $w=v_2(\alpha)\ge0$, the minimum of $(k-1)w-v_2(k)$ can occur only at powers of two (at $w=0$ the unique minimum is the largest power). At $w>0$ a root requires a tie, necessarily between exactly two consecutive powers of two, because the joining slopes are strictly increasing. Comparing the two reduced leading terms for $\alpha,\eta\alpha$ forces $\eta^{2^j}=1$ after reduction for some $j$. Odd-order roots of unity reduce injectively, contradiction. Thus **every** conjugate of $\alpha$ has negative valuation. Its primitive irreducible polynomial $g$ reduces to a constant modulo 2: divide by its constant term and view all remaining coefficients as symmetric functions of the inverse roots. With $2^e\le b<2^{e+1}$, $h$ reduces to a polynomial of degree $2^e-1$ modulo 2, and divisibility by $g$ gives $\deg g\le b-2^e$.

For each prime $\ell\in(b/2,b]$ only coefficient $k=\ell$ of $h/L_b$ has negative $\ell$-adic valuation. Its Newton polygon has segments accounting for root valuations $1/(\ell-1)$ and $-1/(b-\ell)$, with the latter absent for $\ell=b$. For $b\ge11$ we have $\ell-1>b-2^e$ (the only numerical equality could have $\ell=2^e$, not prime). Hence the positive valuation is impossible for a factor of degree $\deg g$, by the local ramification denominator. If the negative slope exists, all conjugates of $\alpha$ have that valuation, so the rational norm gives $(b-\ell)\mid\deg g$. Also reduction modulo $\ell$ gives $\deg g\le b-\ell$, just as at 2, now using $\deg(h\bmod\ell)=\ell-1$. This would force $\deg g=b-\ell$ for each such prime. There are at least two distinct primes in that interval for $b\ge11$ ([Ramanujan's bound $R_2=11$, as recorded by Sondow](https://arxiv.org/abs/0907.5232)), a contradiction. For small prime $b$ the sole slope at $\ell=b$ suffices (or $b=2$ is degree one). For the remaining $b=4,6,8,9,10$, the terminal 2-adic segment is absent or is itself a two-term face with power-of-two horizontal length; the same reduction argument therefore excludes odd-order ratios on the terminal segment too.

For a leading harmonic band at a tame prime, the stationary-root condition reduces to a root of $Xh(X)$ after a Frobenius power and multiplication by a unit. Thus the bound applies to any distinct stationary pair of equal odd powers in that regime. It is compatible with the actual $b=14$ cubic examples above.
