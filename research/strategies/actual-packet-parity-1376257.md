# Exact odd-parity isolation at one prescribed degree

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) and the finite relative-order tests of [#811](https://github.com/porarrirr/yamamura-conjecture/pull/811). Put $q=1376257$, $n=q^2=1894083330049$ in strict Q3, $R=R_q(n)$, $S=R_{q^2}(n)$ and $W=RS$. Exactly one rational prime at or below $n$ has odd $W$-valuation: it is $p_0=99896990603$, with valuation one. The restrictions of the two packet parity vectors to primes **above $n$** are independent. In particular there is a second, distinct rational prime of odd $W$-valuation above the degree. This does not identify that prime.

## Exhaustive lower-range reduction

The odd part of $q-1$ is 21. At primes with even order modulo $q$, both packets have even depth by the residue degree; at $2,q$ the cleared reduction is monomial and there is no contact. For the other primes $p\le n$ put $f=\operatorname{ord}_q p$, $Q$ equal to the largest $p$-power at most $n$, and $b=\lfloor n/Q\rfloor$. The normalized nonmonomial part is the Frobenius transform of $H_b(X)=\sum_{j=1}^b X^j/j\bmod p$. If $b\le f$, its nonzero-root polynomial has degree $b-1<f$, excluding both packets. The C++ arithmetic-progression sieve below enumerates **all** remaining primes by first taking the correct odd-order residues modulo $q$ and the bound $p\le n/(f+1)$, then sieving by every prime at most $q$. The four counts for $f=1,3,7,21$ are 25,844, 26,691, 40,816, 31,145.

For all 124,496 candidates $p^{21}\not\equiv1\bmod q^2$, so the residue degree in the upper packet jumps by $q$. Since $b<q$ for every $p\ne q$ this rules out every upper contact. In the lower packet test $\gcd(H_b/X,X^q-1)$ modulo $p$. The only nontrivial answer is the linear root $x=58905503814$ at $p_0$, $b=18$. This exhausts all small primes capable of an odd valuation, not necessarily all small unit-square factors.

## Exact depth of the sole contact

At $p_0$, let $x_1=x^{p_0}\bmod p_0^2$ be the Teichmüller lift. The multiples of $p_0$ contribute $H_{18}(x_1)$ to the normalized value. For the nonmultiples, with $p=p_0$ and $t=19p-n-1$, sum the full 19 finite-log blocks and remove the terms $19p-k$, $1\le k\le t$. Modulo $p$, the nonmultiple contribution to the divided digit is therefore
$$
L_1(x)\sum_{b=0}^{18}x^b + x^{19}\sum_{k=1}^{t}\frac{x^{-k}}k,
\qquad L_1(x)=\frac{1-x^p-(1-x)^p}{p}\pmod p .
$$
The block algorithm below computes the tail by a rational-function numerator over $\prod_{i=1}^M(X+i)$, evaluating all block offsets on a product/remainder tree. It is exact and does not iterate over billions of terms. The total divided digit is $5972927260\ne0$, including the normalized constant term. Thus $v_{p_0}(W)=1$.

## What forces parity beyond the degree

At the second-band probes 631361110019 and 631361110139 the two norm squareclasses are tested by the residues of $(2^q+1)/3$ and $(2^n+1)/(2^q+1)$ respectively in lower-then-upper order. The pairs of characters are $(-,+)$ and $(+,-)$, both unchanged after removing the sole small factor $p_0$ because $p_0$ is a residue at both probes. Thus two independent linear characters on the rational packet squareclasses strictly above $n$ are obtained. Were their sum zero, the two characters would agree, a contradiction. The probes themselves are **unit tests** and need not divide either norm.

The degree is above the original main Lean prefix but is **not residual**, since the displayed second-band tests already prove nonsquareness. It is within the later enumeration of [#890](https://github.com/porarrirr/yamamura-conjecture/pull/890). The new conclusion is isolation of actual depths, not a first nonsquareness certificate.

### Replay

Run the following C++17 program with GNU 128-bit integer support, redirecting its standard output to `/tmp/packet-candidates.txt`, then the two Python scripts (python-flint 0.9.0 and SymPy 1.14.0). The independent replay passed the full candidate counts, all gcd tests, the exact depth, and both unit probes. Lean formalization not run.

```cpp
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using U=uint64_t;
using W=__uint128_t;
U mul(U a,U b,U p){return W(a)*b%p;}
U pw(U a,U n,U p){U r=1;for(;n;n>>=1,a=mul(a,a,p))if(n&1)r=mul(r,a,p);return r;}
int main(){
 const U q=1376257,n=q*q,w=1177877;
 std::vector<bool> sieve(q+1,true);sieve[0]=sieve[1]=false;
 std::vector<U> primes;
 for(U p=2;p<=q;p++)if(sieve[p]){
   primes.push_back(p);
   if(p<=q/p)for(U j=p*p;j<=q;j+=p)sieve[j]=false;
 }
 assert(sieve[q]&&pw(w,21,q)==1&&pw(w,7,q)!=1&&pw(w,3,q)!=1&&q-1==21*65536);
 U r=1;
 for(U i=0;i<21;i++,r=r*w%q){
   U f=21/std::gcd(i,U(21)),top=n/(f+1),K=(top-r)/q;
   std::vector<bool> ok(K+1,true);
   for(U p:primes)if(p!=q){
     U k=((p-r%p)*pw(q%p,p-2,p))%p;
     if(k>=ok.size())continue;
     for(;k<=K;k+=p)if(r+q*k!=p)ok[k]=false;
   }
   for(U k=0;k<=K;k++)if(ok[k]){
     U p=r+q*k;if(p<=2)continue;
     U M=p;while(M<=n/p)M*=p;
     U b=n/M;if(b<=f)continue;
     std::cout<<p<<" "<<f<<" "<<b<<" "<<(pw(p,21,n)==1)<<"\n";
   }
 }
}
```

```python
from collections import Counter
from flint import nmod_poly
q=1376257;n=q*q
counts=Counter();hits=[]
for line in open('/tmp/packet-candidates.txt'):
 p,d,b,u=map(int,line.split())
 assert not u
 counts[d]+=1
 inv=[0,1]
 for j in range(2,b+1):inv.append((-(p//j)*inv[p%j])%p)
 h=nmod_poly(inv[1:],p)
 g=h.gcd(nmod_poly([0,1],p).pow_mod(q,h)-1)
 if g.degree()>0:hits.append((p,b,d,str(g)))
assert counts=={1:25844,3:26691,7:40816,21:31145},counts
assert hits==[(99896990603,18,1,'x + 40991486789')],hits
print(counts,hits)
p0=99896990603
from math import isqrt
for p,d,e in [(631361110019, -1,1),(631361110139,1,-1)]:
 assert all(p%r for r in range(2,isqrt(p)+1)) and 2*p<=n<3*p
 a=pow(2,q,p)+1; b=pow(2,n,p)+1
 v=a*pow(3,-1,p)%p; w=b*pow(a,-1,p)%p
 assert pow(v,(p-1)//2,p)==d%p and pow(w,(p-1)//2,p)==e%p
 assert pow(p0,(p-1)//2,p)==1
print('both independent upper-range masks pass')
```

```python
from flint import nmod_poly as F
from sympy import isprime

def tail(t,x,p,m=65536):
    def polys(i,j):
        if j==i+1:
            return F([i,1],p),F([pow(x,i,p)],p)
        k=(i+j)//2
        A,B=polys(i,k); C,D=polys(k,j)
        return A*C,B*C+D*A
    D,E=polys(1,m+1)
    h=t//m
    T=[]
    P=[F([(-j*m)%p,1],p) for j in range(h)]
    while len(P)>1:
        T.append(P)
        P=[P[i]*P[i+1] if i+1<len(P) else P[i] for i in range(0,len(P),2)]
    def ev(A):
        vals=[A]
        for level in reversed(T):
            vals=[vals[i//2]%f for i,f in enumerate(level)]
        return [int(v[0]) for v in vals]
    d=ev(D);e=ev(E)
    return (sum(pow(x,j*m,p)*e[j]*pow(d[j],-1,p) for j in range(h))
            +sum(pow(x,i,p)*pow(i,-1,p) for i in range(h*m+1,t+1)))%p

q,p,x=1376257,99896990603,58905503814
n=q*q
assert isprime(q) and isprime(p) and n//p==18 and pow(x,q,p)==1 and x!=1
P=p*p; X=pow(x,p,P)
H=sum(pow(X,j,P)*pow(j,-1,P) for j in range(1,19))%P
assert H%p==0
L=(1-pow(x,p,P)-pow(1-x,p,P))%P
assert L%p==0
t=19*p-n-1
R=tail(t,pow(x,-1,p),p)
S=(L//p*sum(pow(x,b,p) for b in range(19))+pow(x,19,p)*R)%p
d=(1+S+H//p)%p
assert (R,S,H//p,d)==(29149066208,86500395764,19369522098,5972927260)
print('depth exactly one verified',p,d)
```
