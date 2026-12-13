# Exact harmonic transport from the upper conductor

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) and the fixed-upper obstruction in [#880](https://github.com/porarrirr/yamamura-conjecture/pull/880). This transport uses the true absolute offsets, not just differences within residue classes. It gives a way to test local depth and angular cancellation, not a uniform contradiction.

Let $q$ be odd prime, $n=q^2$, $d=n-q$, $F=F_n$, and $Y=\mu_n\setminus\mu_q$. For any $x^q=1$ define $t=y^q$, $u=x/y$ and the kernel
$$
K(x,y)=(1-t)\left(\frac{d}{1-u}+\sum_{s=1}^{q-1}s u^s\right)
       =\sum_{s=0}^{q-1}(s-(d+s)t)u^s .
$$
Then
$$
dF(x)=q+\frac1q\sum_{y\in Y}K(x,y)F(y),
\qquad\text{equivalently}\qquad
n(q-1)F(x)=n+\sum_{y\in Y}K(x,y)F(y).
$$
These are equalities over the cyclotomic field. They hold at all precisions at a split prime $p>n$; all displayed denominators are units there.

## Exact coefficient input

Remove the degree-$n$ term by putting $\widehat F=F-(X^n-1)/n$. Reduce modulo $\Phi_n$ by subtracting $\Phi_n\sum_{s=0}^{q-1}X^s/(d+s)$, leaving $H$ of degree $<d$. For $1\le s<q$, $H_s=1/s-1/(d+s)$, hence $1/(d+s)=sH_s/d$. Thus on the lower roots
$$
(q-1)F(x)=1+(q-1)H(x)+\sum_{s=1}^{q-1}sH_s x^s.
$$
At upper roots $H(y)=F(y)$. Lagrange interpolation at the primitive roots, using $\Phi_n'(y)=ny^{-1}/(y^q-1)$, gives $n H(x)=q\sum_{y\in Y}(1-y^q)F(y)/(1-x/y)$. Orthogonality over $\mu_n$ gives $n H_s=\sum_{y\in Y}(1-y^q)y^{-s}F(y)$ for $s<q$: the wraparound term at $s-q\bmod n$ is outside $\deg H<d$. Substituting proves the formula; $u^q=1/t$ gives the polynomial version of $K$.

## Rank and inverse orientations

Fix a primitive parent $t=y^q$. Over $\mathbf F_p$ at $p\equiv1\bmod n$, the map from its $q$ children to all $q$ lower roots factors through two invertible Fourier matrices and the diagonal coefficients $s-(d+s)t$. Therefore its rank is $q$, or $q-1$ if and only if $t=s/(d+s)$ for some $1\le s<q$. No two distinct $s$ give the same $t$. Both inverse parents cannot be rank-deficient, since this would force $d+s+s'=0\bmod p$ but $0<d+s+s'<p$.

For an individual upper root, $K(x,y)=0$ forces
$$
x/y=\frac{dt-q}{(d-1)t-(q-1)}=:R(t)
$$
by the finite geometric derivative. The numerator and denominator cannot both be zero. So at most one lower coordinate can be insensitive to this upper digit. Moreover $K(x,y)$ and $K(x^{-1},y^{-1})$ cannot both vanish: the numerator of $R(t)R(t^{-1})-1$ is $(n-1)(2-t-t^{-1})\ne0$.

More generally, let $y_1,\ldots,y_h$ be distinct marked upper roots. For a nonzero vector $v$, $L(x)=\sum_i v_i K(x,y_i)$ has at most $2h-1$ zero rows on $\mu_q$. To see this, use
$$
K(x,y)=(1-t)\frac{d-q/t+(1-d+(q-1)/t)u}{(1-u)^2}.
$$
Clearing the $h$ denominators gives degree at most $2h-1$, and evaluating its numerator at a pole $x=y_i$ with $v_i\ne0$ gives a nonzero value (the single term contributes $(1-t)(1-1/t)$ times nonzero factors). Thus any $2h$ lower coordinates, when available, determine the digits of $h$ specified missing upper values; $4h$ coordinates distinguish two distinct completions each supported on at most $h$ unspecified positions. This statement concerns the fixed linear kernel, not independence of arbitrary assignments satisfying all harmonic equations.

## A one-pair parity and angular test

Suppose exactly one upper root $y_0$ is singular modulo $p>n$, and put $t=y_0^q$. Its value can also be recovered from the regular children of its own parent:
$$
G=F(y_0)=q+\sum_{j=1}^q t^j/j-\sum_{y^q=t,\ y\ne y_0}F(y).
$$
Write $c_x=K(x,y_0)/(n(q-1))$ and let $E_x$ be the constant plus regular-column part of the displayed transfer, so $F(x)=E_x+c_xG$. Among $x\ne1$, precisely those with $E_x=0\bmod p$ are lower contacts. If there is exactly one at $x_0$ and all values are nonzero, put $J=c_{x_0}+E_{x_0}/G$. For the full conductor product $W$,
$$
v_p(W)=2v_p(G)+v_p(J).
$$
Its angular quadratic character is that of the angular unit of $J$ times all regular $F(y)$ and all regular $E_x$, taken modulo $p$. Indeed the two singular factors multiply to $G^2J$, and the common multiplier $L^{n-1}$ is a unit square. If $v_p(E_{x_0})>v_p(G)$ and $c_{x_0}$ is a unit, the sign of that angular unit is the sign of $c_{x_0}$. In the tied-depth case the exact quotient still applies, but supplies no automatic nonsquareness. Different valid expansions change $E_x$ and $c_x$ together; $J=F(x_0)/G$ is invariant.

The replay below checks every transfer row, all parent sums, connection to inverse orientations, and the diagonal rank criterion modulo $p^2$ in four small split cases. It recovers the actual lower residue $80$ as a singularity at $(q,p)=(5,751)$. This is not a claim of a one-pair mixed singularity at these cases. No Lean verification of this theorem was run.

```python
from math import isqrt

def check(q, p):
    n=q*q
    d=n-q
    M=p*p
    assert p>n and (p-1)%n==0
    assert all(p%d0 for d0 in range(2,isqrt(p)+1))
    z0 = next(z for z in range(2,p) if pow(z,n,p)==1 and pow(z,q,p)!=1)
    z=pow(z0,p,M)
    assert pow(z,n,M)==1 and pow(z,q,M)!=1
    low=[pow(z,q*j,M) for j in range(q)]
    upper=[pow(z,j,M) for j in range(1,n) if j%q]
    coeff=[1]+[pow(j,-1,M) for j in range(1,n+1)]
    def value(y):
        acc=0
        for a in reversed(coeff): acc=(acc*y+a)%M
        return acc
    vals={y:value(y) for y in upper}
    for x in low:
        acc=n
        for y in upper:
            t=pow(y,q,M)
            u=x*pow(y,-1,M)%M
            K=sum((s-(d+s)*t)*pow(u,s,M) for s in range(q))%M
            direct=(1-t)*(d*pow((1-u)%M,-1,M)+sum(s*pow(u,s,M) for s in range(1,q)))%M
            assert K==direct
            ui=pow(u,-1,M); ti=pow(t,-1,M)
            invK=sum((s-(d+s)*ti)*pow(ui,s,M) for s in range(q))%M
            assert K%p or invK%p
            acc=(acc+K*vals[y])%M
        assert acc==n*(q-1)*value(x)%M
    for t in low[1:]:
        tt=pow(t,-1,M)
        fibre=[y for y in upper if pow(y,q,M)==t]
        H=(q+sum(pow(t,j,M)*pow(j,-1,M) for j in range(1,q+1)))%M
        assert sum(vals[y] for y in fibre)%M==H
        zero=lambda w:sum((s-(d+s)*w)%p==0 for s in range(q))
        assert zero(t)<=1 and zero(t)*zero(tt)==0
    print(q,p,len(low),len(upper),[x%p for x in low if value(x)%p==0])

for q,p in ((5,151),(5,751),(7,197),(7,491)):
    check(q,p)
```

## Sublinear exceptional parent count

Let $U(T)=dT-q$ and $V(T)=(d-1)T-(q-1)$. A parent admitting any invisible child/lower-coordinate entry has
$$
t^q=1,\qquad t(U(t)/V(t))^q=1.
$$
Both linear factors are nonzero at such a parent, and have distinct nonzero roots since their determinant is $n-1\ne0$ in the residue field.

Let positive $A,B,C,D$ satisfy $AB\le q$, $D<p$, $ABC>AD+D(D-1)$, and $A-1+q(B-1)<p$. Take auxiliary polynomials of separate $X,Y,Z$ degrees $<A,<B,<C$. Apply
$$
XUV\partial_X+qUV\,Y\partial_Y+
[UV+qX(U'V-UV')]\,Z\partial_Z
$$
$j$ times, $0\le j<D$, and require vanishing identically in $X$ after setting $Y=Z=1$. At most $AD+D(D-1)$ homogeneous linear equations result, so a nonzero auxiliary exists. After substituting $Y=X^q,\ Z=X(U/V)^q$, the derivation becomes $XUV\,d/dX$. The substituted polynomial is nonzero: at the root $\alpha$ of $U$, its lowest $Z$ coefficient after substitution is a nonzero polynomial on at most $AB$ distinct exponents smaller than $p$. By the falling-factorial Vandermonde on those exponents at $\alpha\ne0$, its vanishing order is less than $AB$, whereas every higher $Z$ term gains at least $q$. After clearing denominators the degree is at most $A-1+q(B+C-2)+C-1$. At each exceptional parent the chosen derivatives vanish and $XUV\ne0$, yielding order at least $D$. The degree divided by $D$ bounds their number.

With $m=\lfloor q^{1/3}\rfloor$, take $A=m^2,B=C=m,D=\lfloor m^2/2\rfloor$ for sufficiently large $q$. This gives at most $(4+o(1))q^{2/3}$ exceptional parents. The conclusion bounds the parents where one column may be invisible at one lower root; it does not determine a sign at a given actual contact.

```python
from math import isqrt

def prime(p):
    return p >= 2 and all(p % d for d in range(2,isqrt(p)+1))

for q in (257,521,1031):
    assert prime(q)
    n = q*q
    d = n-q
    p = next(2*k*n+1 for k in range(1,200) if prime(2*k*n+1))
    x = next(pow(a,(p-1)//q,p) for a in range(2,p)
             if pow(a,(p-1)//q,p)!=1)
    m = 1
    while (m+1)**3 <= q:
        m+=1
    A,B,C,D = m*m,m,m,m*m//2
    assert A*B<=q and D<p and A*B*C>A*D+D*(D-1)
    cap = (A-1+q*(B+C-2)+C-1)//D
    hits = 0
    for j in range(1,q):
        t=pow(x,j,p)
        U,V=(d*t-q)%p,((d-1)*t-(q-1))%p
        if U*V%p and t*pow(U*pow(V,-1,p)%p,q,p)%p==1:
            hits+=1
    assert hits<=cap<q-1
    print(q,p,hits,cap)
```

## Entire-parent elimination

A separate exact identity removes every child of any selected set of parents, rather than requiring those values individually. Let $T\subseteq\mu_q\setminus\{1\}$ have size $m$ with $2m+1<q$. Set $P(Z)=\prod_{t\in T}(1-tZ)^2$ and $R(Z)=(Z-1)P(Z)=\sum_a r_aZ^a$. Then for every $x^q=1$,
$$
nP(1)F(x)=n-\sum_{\substack{y\in Y\\y^q\notin T}}F(y)
 \sum_a r_a(y^q)^{-a}\sum_{s=0}^{q-1}(s+qa)(x/y)^s.
$$

To prove this, let $C_s$ be the sum of the coefficients of $\widehat F$ in residue class $s$ modulo $q$ and define
$$
L_a(x)=\sum_{y\in Y}F(y)(y^q)^{-a}\sum_{s=0}^{q-1}(s+qa)(x/y)^s.
$$
Orthogonality gives $L_a(x)+n[a=0]=n\sum_sx^s-q\sum_s sC_sx^s-naF(x)$ for $0\le a<q$: the coefficient at every positive index $s+qa$ is exactly $1/(s+qa)$, and the zero index has zero weight. This is affine in $a$. Taking the linear combination with coefficients $r_a$ kills constants and applies slope $R'(1)=P(1)$. At an omitted parent, each omitted child contributes a sequence of the form $t^{-a}(A+aB)$, killed by the double factor of $R$; also $r_0=-1$. These facts give the identity.

At a completely split prime $p>n$, $P(1)$ is a unit. Thus when at most $(q-2)/2$ parents meet the **actual** upper contacts, all lower values and angular digits can be recovered to any precision from regular upper values alone. A bound on parents with odd aggregate depth does not imply that hypothesis: even-depth upper contacts count as well. The identity does not prevent the regular upper complement from producing a lower zero. Exact modular checks of all rows modulo $p^2$ passed for the displayed prefixes of omitted parents at $(q,p)=(5,151),(7,197),(11,727)$.

```python
def check(q,p):
    n=q*q
    mod=p*p
    z0=next(z for z in range(2,p) if pow(z,n,p)==1 and pow(z,q,p)!=1)
    z=pow(z0,p,mod)
    parents=[pow(z,j*q,mod) for j in range(1,q)]
    upper=[pow(z,j,mod) for j in range(1,n) if j%q]
    def F(x):
        return (1+sum(pow(x,j,mod)*pow(j,-1,mod) for j in range(1,n+1)))%mod
    for k in range(1,(q-2)//2+1):
        omitted=parents[:k]
        P=[1]
        for t in omitted:
            for _ in range(2):
                b=[0]*(len(P)+1)
                for j,v in enumerate(P):
                    b[j]=(b[j]+v)%mod
                    b[j+1]=(b[j+1]-t*v)%mod
                P=b
        r=[0]+P
        for j,v in enumerate(P):
            r[j]=(r[j]-v)%mod
        c=[(y,F(y),pow(pow(y,q,mod),-1,mod)) for y in upper if pow(y,q,mod) not in omitted]
        for x in [1]+parents:
            S=0
            for y,f,t_inv in c:
                u=x*pow(y,-1,mod)%mod
                S+=f*sum(v*pow(t_inv,a,mod)*sum((s+q*a)*pow(u,s,mod) for s in range(q)) for a,v in enumerate(r))
            assert (n*sum(P)*F(x)-n+S)%mod==0
for q,p in [(5,151),(7,197),(11,727)]:
    check(q,p)
```

## Reconstruct both upper and lower erased fibres

The lower parent $1$ and missing primitive parents can be included in one system. Let $T\subseteq\mu_q$ be the entire erased set, $h=|T|$, and assume $2h-1<q$. Write
$$C_{t,s}=\sum_{y^q=t}F(y)y^{-s}\qquad (0\le s<q).$$
Full $n$-th-root orthogonality gives, for $0\le a,s<q$,
$$
(s+qa)\sum_{t\in\mu_q}t^{-a} C_{t,s}=n(1-[s=a=0]).
$$
At the zero index both sides vanish; every other coefficient is the actual $1/(s+qa)$. For $t_0\in T$ write $P(Z)=(Z-t_0^{-1})\prod_{t\in T,\ t\ne t_0}(1-tZ)^2$ and $D(Z)=ZP'(Z)$. Multiply each equation in $a$ by the corresponding coefficient of $P$, and sum. The erased parents other than $t_0$ have zero multiplier; the multiplier at $t_0$ is $qD(t_0^{-1})$. Thus
$$
\frac{C_{t_0,s}}q
=
\frac{n(P(1)-[s=0]P(0))-\sum_{t\notin T} C_{t,s}\big(sP(t^{-1})+qD(t^{-1})\big)}
 {nD(t_0^{-1})}.
$$
Restore $F(y)$ for $y^q=t_0$ by summing $(C_{t_0,s}/q)y^s$ over $s$. This also applies modulo $p^k$ for every $k$ at a completely split $p>n$, since the parent differences and $q$ are units. If $1\in T$ and $T$ contains every upper singular parent, neither lower values nor upper singular values are needed as input.

The following integer replay completely erases a singular parent and the lower parent, then recovers every erased value modulo $p^2$ from regular values, including strict-Q3 cases $79^2,167^2$. These are existing nonsquare degrees, not new degree coverage. The reconstruction does not force the result to be nonsquare for other inputs.

```python
for q,p,j0,k0 in [(37,82141,849,17134),(79,137303,1380,122963),(167,278891,14030,45711)]:
    n=q*q; M=p*p; z=pow(2,p*((p-1)//n),M)
    assert pow(z,n,M)==1 and pow(z,q,M)!=1
    def ev(f,x):
        v=0
        for b in reversed(f):
            v=(v*x+b)%M
        return v
    A=[1+pow(n,-1,M)]+[pow(j,-1,M) for j in range(1,n)]
    T={1,pow(z,j0*q,M)}
    assert len(T)==2
    regular={}; erased={}; hits=[]
    for i in range(q):
        u=pow(z,i*q,M); c=[ev(A[s::q],u) for s in range(q)]
        ys=[pow(z,i+b*q,M) for b in range(q)]
        vals=[ev(c,y) for y in ys]
        hits.extend((i+b*q,v//p) for b,v in enumerate(vals) if v%p==0)
        if u in T:
            erased[u]=(ys,vals)
            continue
        row=[]; iv=[pow(y,-1,M) for y in ys]
        for s in range(q):
            row.append(sum(vals)%M)
            vals=[v*w%M for v,w in zip(vals,iv)]
        regular[u]=row
    assert hits==[(j0,k0)]
    for t in T:
        v=next(iter(T-{t})); a=pow(t,-1,M)
        P=[-a,1+2*a*v,-2*v-a*v*v,v*v]; D=[j*b for j,b in enumerate(P)]
        c=[n*(ev(P,1)-(P[0] if s==0 else 0)) for s in range(q)]
        for u,row in regular.items():
            b=pow(u,-1,M); f,g=ev(P,b),ev(D,b)
            c=[(x-row[s]*(s*f+q*g))%M for s,x in enumerate(c)]
        c=[x*pow(n*ev(D,a),-1,M)%M for x in c]
        ys,vals=erased[t]; assert [ev(c,y) for y in ys]==vals
    print(q,p,j0,k0)
```
