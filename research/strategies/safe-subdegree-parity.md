# A deterministic lower-layer valuation certificate at p=2q+1

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) and the relative-order exclusion of [#811](https://github.com/porarrirr/yamamura-conjecture/pull/811). This computes an actual rational odd valuation in a subdegree sector, rather than inferring it from independent signed rows.

Let $q\ge5$ and $p=2q+1$ be prime, $n=q^2$, $b=(q-1)/2$. The upper residue degree at $p$ is $q$. The mod-$p$ reduction of $pF_n$ is $H_b(X^p)$, with $H_j(X)=\sum_{i=1}^jX^i/i$, so it cannot vanish on upper primitive roots of degree $q>b$. On lower roots only $H_b(x)=0$ needs checking. For Teichmüller $x$, complete nonmultiple index blocks and the last partial block give
$$
pF_n(x)\equiv H_b(x)+p\left(1+\Big(\sum_{a=0}^{b-1}x^a\Big)L_1(x)+x^b H_{b+1}(x)\right)\pmod {p^2},
$$
where $L_1(X)=\sum_{i=1}^{p-1}X^i/i\bmod p$. At a singular nonidentity lower root, $x^b H_{b+1}(x)\equiv x^q/(b+1)=4\bmod p$. Thus one can check its true first angular digit without forming a polynomial of degree $n$.

For the contact scan, use $x=u^4$ with $u=1,\ldots,q$ representing $\mu_q$ bijectively. Sum $L_1$ over $\pm u,\pm iu$, in the unramified quadratic algebra with $i^2=-1$. Orthogonality of the four powers gives $H_b(u^4)$. Since $L_1(X)=(1-X^p-(1-X)^p)/p\bmod p$, the zero test for $u>1$ is
$$
4-(1+u)^p+(u-1)^p-2\operatorname{Re}(1+iu)^p=0\bmod p^2.
$$
This costs $O(q\log p)$ modular arithmetic for the scan and $O(q)$ extra per contact. The last digit is computed by a factorial recurrence.

At $q=1{,}284{,}329$, $n=1{,}649{,}500{,}980{,}241$, $p=2{,}568{,}659$, the checker below finds exactly one lower contact, indexed by $u=872362$, and its divided digit is $498243\ne0$. Thus the actual full conductor product has $p$-valuation 1. This degree is above the main branch's Lean-checked prefix. It is **not a new residual degree**: the separate second-band check at $223^5$ already gives a witness. This is an independently replayable odd valuation and a small subdegree algorithm, not a uniform witness for all $q$.

Verification: standard Python replay of this arithmetic passed. No Lean formalization of the method or the displayed certificate was run.

```python
from math import isqrt
q=1284329
p=2*q+1
M=p*p
b=(q-1)//2
n=q*q
assert all(m%d for m in (q,p) for d in range(2,isqrt(m)+1))
K=1<<(n.bit_length()-1)
assert 3*K<2*n and 4*n<7*K
def realpow(u):
    a,b,c,d,e=1,u,1,0,p
    while e:
        if e&1:
            c,d=(c*a-d*b)%M,(c*b+d*a)%M
        a,b=(a*a-b*b)%M,2*a*b%M
        e//=2
    return c
hits=[u for u in range(2,q+1)
      if (4-pow(1+u,p,M)+pow(u-1,p,M)-2*realpow(u))%M==0]
assert hits==[872362]
x=pow(pow(hits[0],4,p),p,M)
y=D=1
S=0
for j in range(1,b+1):
    y=y*x%M
    S=(j*S+y*D)%M
    D=D*j%M
assert S%p==0 and pow(x,q,M)==1
h=S//p*pow(D,-1,p)%p
l=(1-x-pow(1-x,p,M))%M
assert l%p==0
l//=p
g=(1-y)*pow(1-x,-1,p)%p
assert (x,h,l,g,(h+5+l*g)%p)==(6270342831170,177741,1679960,1865865,498243)
print(q,n,p,hits,498243)
```

## Pure prime-power towers

Fix primes $q,p=2q+1$ as above. At $n=q^{2a}$, the residue degree for roots of order $q^j$, $j\ge2$, is $q^{j-1}$, by lifting the multiplicative order. Thus whenever the leading base-$p$ band remains $b=(q-1)/2$, only the same order-$q$ lower contacts are possible. At a Teichmüller lower root the normalized digit modulo $p^2$ depends on the next base-$p$ digit $r$ via $x^b H_r(x)$, plus the fixed two terms from the leading strip and full blocks. For leading exponent at least 2 the constant drops. For $q=1284329$ the sole lower contact has no zero as $r$ ranges over $0,\ldots,p-1$ (full exact scan below). Thus every pure-power degree in that leading band has valuation one. The strict-Q3 and base-$p$ intervals simultaneously recur with bounded gaps in the exponent $a$, because they contain the interior phase at $a=1$ and any neighborhood of a point on a compact torus rotation orbit returns with bounded gaps. No rational independence assertion is needed.

For $q=1296059,p=2592119$, the base degree $q^2$ has precisely two lower contacts $884836,1088897$, both depth one. Keep its leading band $b=648029$ but prescribe next digits $r=73269$ and $s=37547$. The lower-depths then become exactly one and two, giving rational valuation three. Here is a three-digit computation: for Teichmüller $x$ write $G_k=\sum_{a<k}x^a$, $J_b=\sum_{a<b}a x^a$, $L_1=H_{p-1}$ and $D_k=\sum_{1\le j\le k}x^j/j^2$. For leading exponent at least 3 the normalized value is, modulo $p^3$,
$$
H_b + p\bigl[G_b L_1+x^bH_r-p(J_bD_{p-1}+b x^b D_r)\bigr]
   + p^2\bigl[G_{bp+r}L_1+x^{bp+r}H_s\bigr].
$$
Group indices in the top three denominator strips, using $(ap+i)^{-1}\equiv i^{-1}-ap/i^2$ in the second; the third only needs $i^{-1}\bmod p$. The checker evaluates the depth-two third digit first at $s=0$ and then, as checked below, the nonzero digit persists when $s$ increases to 37547.

The actual pure exponent $a=2091954653306198$ gives the three required base-$p$ digits and strict Q3. This is certified by strict logarithmic inequalities using fractional binary range reduction and integer bounds on the tail of the atanh series, not by forming the enormous power. Again these simultaneous windows recur with bounded gaps in $a$ since they have one interior orbit point. This is a fixed prime-power family, not a condition on all prime powers.

Independent exact replay (Python standard library):

```python
from math import isqrt
from array import array

def prime(x):
    return x>1 and all(x%d for d in range(2,isqrt(x)+1))

def contacts(q):
    p=2*q+1; P=p*p
    assert prime(q) and prime(p)
    def realpow(u):
        a,b,c,d,e=1,u,1,0,p
        while e:
            if e&1: c,d=(c*a-d*b)%P,(c*b+d*a)%P
            a,b=(a*a-b*b)%P,(2*a*b)%P
            e//=2
        return c
    return [(u,pow(u,4,p)) for u in range(2,q+1)
            if (4-pow(1+u,p,P)+pow(u-1,p,P)-2*realpow(u))%P==0]

def H(k,x,m,d=1):
    D=y=1;S=0
    for j in range(1,k+1):
        t=j**d
        y=y*x%m;S=(S*t+y*D)%m; D=D*t%m
    return S*pow(D,-1,m)%m

def G(k,x,m):
    return (1-pow(x,k,m))*pow(1-x,-1,m)%m

q=1284329; p=2*q+1; b=(q-1)//2; z=2189565; x=pow(z,p,p*p)
s=H(b,x,p*p)
assert s%p==0
l=(1-x-pow(1-x,p,p*p))%(p*p)
assert l%p==0
d=(s//p+G(b,x,p)*(l//p))%p
assert d==498238 # constant omitted, and r=0
u=pow(z,b,p)
iv=array('I',[0,1])
for j in range(2,p):
    iv.append(p-p//j*iv[p%j]%p)
assert d
for r in range(1,p):
    u=u*z%p; d=(d+u*iv[r])%p
    assert d
print("whole second-digit row passes for q=1284329",flush=True)

q=1296059; p=2*q+1; b=(q-1)//2; r=73269
assert contacts(q)==[(449090,884836),(853829,1088897)]
for z,expected,d0 in [(884836,2196975,1124586),(1088897,2420722,1184630)]:
    x=pow(z,p*p,p**3)
    assert pow(x,q,p**3)==1
    xb=pow(x,b,p**3); h=H(b,x,p**3); L=H(p-1,x,p*p); R=H(r,x,p*p)
    J=(x*G(b,x,p)-b*xb)*pow(1-x,-1,p)%p
    z1=(G(b,x,p*p)*L+xb*R-p*(J*H(p-1,x,p,2)+b*xb*H(r,x,p,2)))%(p*p)
    z2=G(b*p+r,x,p)*L%p
    out=(h+p*z1+p*p*z2)%(p**3)
    assert h%p==0
    assert (h//p+5+G(b,x,p)*L)%p==d0
    if z==884836: assert out%(p*p)==p*expected
    else:
        assert out==p*p*expected
        switched=(expected+pow(x,b*p+r,p)*H(37547,x,p))%p
        assert switched!=0
a=2091954653306198;e=3987534086227022
k=84957207057906346; C=4354159473052727227
assert C==(b*p+r)*p+37547
S=10**70; N=80
assert 2*S*9<8*(2*N+1)*3**(2*N+1)
def T(u,v):
    return sum(2*S*u**j//(j*v**j) for j in range(1,2*N,2))
def L(x):
    h=x.bit_length()-1;w=1<<h
    return h*T(1,3)+T(x-w,x+w)
def chk(terms):
    delta=sum(c*L(x) for c,x in terms)
    err=sum(abs(c)*x.bit_length()*(N+1) for c,x in terms)
    assert delta>err
chk([(2*a,q),(-(e-2),p),(-1,C)])
chk([(-2*a,q),(e-2,p),(1,C+1)])
chk([(2*a,q),(1-k,2),(-1,3)])
chk([(-2*a,q),(k-2,2),(1,7)])
print("both contact depths and strict Q3 certified for q=1296059 anchor")
```
