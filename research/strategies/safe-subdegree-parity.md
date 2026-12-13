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
