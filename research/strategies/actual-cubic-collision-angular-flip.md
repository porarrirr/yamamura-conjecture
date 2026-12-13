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

## Exact classification throughout leading digit 14

The same prime gives a pointwise witness without an arithmetic-progression hypothesis. Let $p=439$, $n$ any odd square, $a=\lfloor\log_p n\rfloor$, $i=v_p(n)$, and assume $\lfloor n/p^a\rfloor=14$. Put $W=\prod_{z^n=1,z\ne1}L F_n(z)$. Then

* if $73\nmid n$, $v_p(W)=0$;
* if $73\mid n$ and $3\nmid n$, $v_p(W)=p^i$, which is odd;
* if $219\mid n$, $v_p(W)=p^i(1+d)$, where $d\in\{1,\ldots,6\}$ is the first nonzero depth in the $35$ tree in the checker below.

There is no assumption $p\nmid n$. In the last case, even $d$ also gives a witness. For example $d=2$ at 875 of the 878 children of the two exceptional second digits.

**Why the tree computes the actual valuation.** Write $n=p^i h$, $t=a-i$, and write a stationary root as $[x]\eta$ with Teichmüller part of order dividing $h$ and $\eta^{p^i}=1$. The reduction of $p^a F_n$ is $x^{p^a}H(x^{p^a})$. The factorization below has three nonlinear irreducible factors of nonsquare norm to $\mathbf F_p$, so their roots cannot have odd order (odd-order elements are squares). The only possible contacts therefore have Teichmüller parts 126 and 35, of orders 73 and 219. Because they lie in $\mathbf F_p$ they are unchanged by Frobenius powers.

For $k<t$ and $A_j=\lfloor n/p^{a-j}\rfloor$, the jet modulo $p^{k+1}$ at such a root is
$$
J_k=\sum_{j=0}^k p^j\sum_{\substack{1\le u\le A_j\\p\nmid u}}[x]^u/u.
$$
The indices of these strips are multiples of $p^{a-k}$, which erase $\eta$, and the normalized constant has depth $a>k$. To enumerate children of a zero prefix at level $k-1$, the $k$-th divided digit changes by $x^{pA_{k-1}+v}/v$ as the last digit increases from $v-1$ to $v$, for $1\le v<p$. The first child is calculated in full precision by grouping into blocks of $p$, using $[x]^p=[x]$, and expanding the denominator to the required precision. The weighted geometric sums in the blocks are evaluated by halving.

For all active parents $A$ (including the initial 14), the interval $[pA,p(A+1))$ contains no square multiple of $73^2$, exactly checked below. If $73\mid n$, $h$ is a square multiple of $73^2$ because $i$ is even. At $k=t$, the prefix $A_t$ would equal $h$; the interval exclusion therefore ensures the first nonzero digit occurs at $k<t$, where the formula is valid. For 126 the first nonzero depth is always 1; for 35 the tree terminates by 6. Each contact ranges over exactly $p^i$ roots in the wild part, and the degree-one Teichmüller roots in question have no further conjugates. This proves the three formulas.

In particular for any prescribed odd $s$, one may enlarge the square root to $s73^v439^w$ with $v,w$ arbitrarily large and obtain strict-Q3 degrees with an odd witness at 439: choose $v$ by the irrational base-439 mantissa rotation to land in an odd-witness subinterval of leading digit 14, then $w$ by an independent irrational binary rotation to place the degree in strict Q3. When $3\mid s$ one can use any interior child with $d=2$. This is not a result for the unchanged square root $s$.


```python
from math import isqrt
from sympy import Poly, symbols
p=439
X=symbols("X")
P=lambda f:Poly(f,X,modulus=p)
H=P(sum(pow(j,-1,p)*X**(j-1) for j in range(1,15)))
F=P(int(H.LC()))
for f in (X-126, X-35, X**2-104*X+39, X**3-179*X**2+55*X-74,
          X**6-129*X**5-38*X**4+29*X**3-162*X**2+17*X-50):
    g=P(f)
    assert g.is_irreducible
    F*=g
    if g.degree()>1:
        norm=(-1)**g.degree()*int(g.nth(0))%p
        assert pow(norm,(p-1)//2,p)==p-1
assert F==H and int(H.eval(1))%p
assert all(p%d for d in range(2,isqrt(p)+1))
for x,order in ((35,219),(126,73)):
    assert pow(x,order,p)==1 and all(pow(x,j,p)!=1 for j in range(1,order))
    z=pow(x,p,p*p)
    initial=sum(pow(z,j,p*p)*pow(j,-1,p*p) for j in range(1,15))%(p*p)
    assert initial%p==0
    u=initial//p
    bad=[]
    for c in range(1,15*p):
        if c%p:
            u=(u+pow(x,c,p)*pow(c,-1,p))%p
        if c>=14*p and not u:
            bad.append(c)
    assert bad==([] if x==126 else [6258,6348])
assert all((n%73**2 or isqrt(n)**2!=n) for n in range(14*p,15*p))
print("All 439 next digits checked")
from math import comb
from functools import cache
@cache
def Z(x,k):
    return pow(x,p**(k-1),p**k)
@cache
def moments(x,k,b):
    if b==0:
        return (0,)*k
    if b==1:
        return (1,)+(0,)*(k-1)
    r=b//2
    a=moments(x,k,r)
    g=pow(Z(x,k),r,p**k)
    return tuple((a[j]+g*sum(comb(j,i)*r**(j-i)*a[i] for i in range(j+1))
                 +(g*g*(2*r)**j if b%2 else 0))%(p**k) for j in range(k))
@cache
def coeffs(x,k,m):
    P=p**k
    z=Z(x,k)
    return tuple(sum(pow(z,j,P)*pow(j,-h-1,P) for j in range(1,m+1))%P for h in range(k))
def strip(x,k,N):
    B,R=divmod(N,p)
    S=moments(x,k,B)
    C=coeffs(x,k,p-1)
    D=coeffs(x,k,R)
    return sum((-p)**i*(S[i]*C[i]+pow(Z(x,k),B,p**k)*B**i*D[i])
               for i in range(k))%p**k
def prefix(x,c,k):
    return sum(p**j*strip(x,k-j,c//(p**(k-1-j))) for j in range(k))%p**k
def kids(x,A,k):
    N=A*p
    y=prefix(x,N,k+1)
    assert y%p**k==0
    u=y//p**k
    yield N,u
    w=pow(x,N,p)
    for j in range(1,p):
        w=w*x%p
        u=(u+w*pow(j,-1,p))%p
        yield N+j,u
tree=[[14],[6258,6348],[2747585,2787057,2787165],
      [1206189910,1206189974],[529517398712],
      [232458138034659,232458138034999],[]]
for k,nodes in enumerate(tree[:-1],1):
    for A in nodes:
        z=isqrt(p*A-1)//73+1
        assert (73*z)**2>=p*(A+1)
    assert [c for A in nodes for c,u in kids(35,A,k) if u==0]==tree[k]
assert all(u for c,u in kids(126,14,1))
print("All levels and terminal odd-square exclusions checked")
```

## Whole dyadic quarters on another leading-band interval

Let $n=m^2$ be odd, $73\mid m$, and put $a=\lfloor\log_{439}n\rfloor$, $i=v_{439}(n)$. If
$$6\cdot439^a\le n<(3323/439)\cdot439^a,$$
then $v_{439}(W)=439^i$ provided $37226181521\nmid m$. On the subinterval of leading digit 6 the latter restriction is not needed. Indeed the degree-five band polynomial at digit 6 has just one odd-order root (order 73), with both quadratic factors of nonsquare norm. At digit 7 it again has a linear root of order 73, while its irreducible quintic has order $73\cdot37226181521$ and is excluded by the extra restriction. The checker verifies all the divided digits: none vanishes in band 6; in band 7 the only vanishing digit is 3323, which is outside the half-open interval. Since $h=n/439^i\ge 73^2>8\cdot439$, $a-i\ge2$, so the same two strips erase the wild part for depth one.

The interval contains an **entire strict third dyadic quarter** when
$$0\le k-2-a\log_2(439)<\log_2(3323/3073),$$
where the quarter is $[(3/2)2^k,(7/4)2^k)$. Irrational rotation gives infinitely many such quarters; their natural density among $k$ is $\log_2(3323/3073)/\log_2(439)>0$. Thus every odd square root in those quarters satisfying the two stated divisibility conditions has this single explicit witness. This is a pointwise family, not all Q3 degrees.

Exact arithmetic replay (SymPy 1.14.0):

```python
from math import isqrt
from sympy import Poly,symbols
p=439
X=symbols("X")
P=lambda h:Poly(h,X,modulus=p)
b6=-73*(X-256)*(X**2+86*X-4)*(X**2-180*X-18)
assert P(b6)==P(sum(pow(j,-1,p)*X**(j-1) for j in range(1,7)))
assert all(pow(u,219,p)==438 for u in (-4,-18,86**2+16,180**2+72))
g=P(X**5+72*X**4+9*X**3-129*X**2+157*X+3)
assert g.is_irreducible and g*P(-188*(X-144))==P(sum(pow(j,-1,p)*X**(j-1) for j in range(1,8)))
def xp(n):
    x,y=P(X),P(1)
    while n:
        if n&1:
            y=x*y%g
        n//=2
        x=x*x%g
    return y
ell=37226181521
assert all(ell%j for j in range(2,isqrt(ell)+1))
assert xp(73*ell)==P(1) and xp(ell)!=P(1) and xp(73)!=P(1)
for b,x,expected in [(6,256,[]),(7,144,[3323])]:
    assert x!=1 and pow(x,73,p)==1
    z=pow(x,p,p*p)
    s=sum(pow(z,j,p*p)*pow(j,-1,p*p) for j in range(1,b+1))
    assert s%p==0
    L=[]
    for c in range(1,(b+1)*p):
        if c%p:
            s+=p*pow(x,c,p)*pow(c,-1,p)
        if c>=b*p and s%(p*p)==0:
            L.append(c)
    assert L==expected
print("factorization, orders and every second digit pass")
```

## Two outside witnesses even in the local-square cells at 439

Infinitely many strict Q3 quarters contain an entire leading-14 band at 439 and are themselves contained in a leading-3 band at 293 and a leading-2 band at 1753. In each such quarter, **every odd square $n=m^2$ with $73\mid m$** has odd full rational valuations at both 293 and 1753. In particular this includes squares from the earlier arithmetic progression where the 439 contact has local squareclass 1 and signs $(-,+)$. This is a coordinated family of blocks, not an outside-witness theorem for all occurrences of that 439 cell.

For 293 the leading cubic harmonic polynomial, after removing its monomial, has roots 56 and 89; the former has order 73 and the latter is a nonsquare. For 1753 the only root is $-2$ of order 73. For both primes every next digit has a nonzero depth-one jet, as checked below. If $i=v_p(n)$, $n/p^i$ is a square multiple of $73^2>(b+1)p$, so $a-i\ge2$ in the indicated leading band. The two contributing strips erase the wild part as above, yielding exactly $v_p(W)=p^i$ at each prime, odd. At the 1753 second-band prime $2^n+1=0\bmod p$; this one valuation result does not exclude membership in the residue-only residual set.

The exact seed is $(a,k,e,f)=(2132,18718,2284,1737)$, with $[14\cdot439^a,15\cdot439^a)$ strictly inside the quarter indexed by $k$, and that quarter strictly inside both other bands. To repeat it, increment $k$ by an integer $u$ such that all three coordinates $u(\log_{439}2,\log_{293}2,\log_{1753}2)$ are simultaneously close to integers. Increment the three band exponents by those integers. After dividing by $2^u$ the three scale factors approach 1, so the strict inclusions survive. Rotation on the compact closure of this cyclic torus orbit gives infinitely many such returns, with bounded gaps. No rational independence is needed. As the bands grow they contain the arithmetic-progression square roots used for both 439 cells.

Independent exact arithmetic replay:

```python
from math import isqrt
for p,b,x in [(293,3,56),(1753,2,1751)]:
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert pow(x,73,p)==1 and x!=1 and 73**2>(b+1)*p
    if b==3:
        assert (56+89+3*pow(2,-1,p))%p==0 and (56*89-3)%p==0
        assert pow(89,(p-1)//2,p)==p-1
    z=pow(x,p,p*p)
    s=sum(pow(z,j,p*p)*pow(j,-1,p*p) for j in range(1,b+1))
    assert s%p==0
    for c in range(1,(b+1)*p):
        if c%p:
            s+=p*pow(x,c,p)*pow(c,-1,p)
        if c>=b*p:
            assert s%(p*p)
a,k,e,f=2132,18718,2284,1737
n=2**k
assert n*6<4*14*439**a<4*15*439**a<7*n
assert 4*3*293**e<6*n<7*n<4*4*293**e
assert 4*2*1753**f<6*n<7*n<4*3*1753**f
```
