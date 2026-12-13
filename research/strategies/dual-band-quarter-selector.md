# A two-band selector on whole recurring Q3 blocks

Refs [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) and the third-band reduction in [#215](https://github.com/porarrirr/yamamura-conjecture/pull/215). Let
$$D=8\prod_{\substack{3\le q\le997\\q\ \mathrm{prime}}}q.$$
There is a fixed bank of 2,561 primes, all at most 2,578,819, and a syndetic set of Q3 block indices such that throughout each sufficiently large block every odd square $n=m^2$ **except possibly** $n\equiv1\bmod D$ has an actual nonsquare rational discriminant. The bank does not decide the remaining congruence class or arbitrary Q3 blocks. The exception has relative density $8\cdot2^{167}/D<10^{-363}$ among odd roots, within these growing blocks.

## A nonsquare in either of two adjacent bands

For a bank prime $p$, write $a=\lfloor\log_p n\rfloor$ and $i=v_p(n)$. If the leading digit $b=\lfloor n/p^a\rfloor$ is 2 or 3, the leading reduction of $p^a F_n$ is $H_b(x^{p^a})$, with $H_b(X)=X+\cdots+X^b/b$. The prime-to-$p$ stationary roots have order dividing $n/p^i$, each with wild multiplicity $p^i$. Frobenius permutes these reduced roots, $p^i$ is odd, and one omits a single identity root. Thus if the resulting product of leading units is nonzero its quadratic character is the following one, also when $p\mid n$.

* For $b=2$ the test is $3(1+2^n)$.
* For $b=3$, take $r,s$ the distinct roots of $2X^2+3X+6$ in $\mathbf F_p$, neither 1. Factoring $H_3$ and taking the product over the nonidentity roots gives, up to squares, $(1-r)(1-s)(1-r^n)(1-s^n)$.

For instance in the latter calculation the product over all tame nonidentity roots of a linear factor is $(1-r^{n/p^i})/(1-r)$ and $r^{n/p^i}=r^n$ in $\mathbf F_p$; restoring the omitted tame identity cancels its even residual multiplicity. Nonzero values in the tests exclude singular roots. A prime in the bank eliminates a residue only when **both** displayed values are nonsquares, so either leading digit suffices.

## Exact finite bank

The checker first carries the residue sets of odd squares from modulus 8 through the odd primes up to 19. On adding a prime $q$, choose primes $p=dq+1$ with $d$ dividing the old modulus and with a split cubic test. The two tests depend only on $n\bmod(p-1)$, so the CRT lift of each survivor is checked exactly. Counts after each stage are $2,5,7,14,12,2,1$. Once the only old survivor is 1, one needs to store just the current square residues $s\bmod q$; their relevant representatives are $1+d((s-1)d^{-1}\bmod q)$. This makes the extension through 997 small despite the final modulus having 416 decimal digits. At $n\equiv1\bmod D$ both tests are nonzero squares for every selected prime. This last assertion describes the bank, not the actual discriminant in the exception.

## Whole blocks recur

Write the strict Q3 block as $3\cdot2^h\le n<3.5\cdot2^h$. For arbitrarily large $h$ with bounded gaps, each $h\log_p2$ in the finite bank is within $1/128$ of an integer $a_p$. This is the elementary recurrence of the identity under a translation on its compact torus orbit closure. Since $p^{1/128}<8/7$ for all bank primes, every $n$ in each such block satisfies $2p^{a_p}<n<4p^{a_p}$. Therefore all bank primes are in one of the two tested bands throughout the block. For an explicit positive lower bound on frequency, partition each of the 2,561 circles into 128 equal bins and subtract the least index in a most populated box among $0,\ldots,N$. This gives at least $\lceil(N+1)/128^{2561}\rceil$ near-return indices up to $N$, including zero. Bounded gaps separately follow by compactness. No joint rational independence is assumed.

The exact replay below uses standard Python and trial division only. The two-band formulae and recurrence are paper arguments; Lean verification not run.

```python
from math import isqrt
def trial(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))
def admissible(p):
    if p in (11,13) or not trial(p):return
    z=pow(-39,(p+1)//4,p) if p%4==3 else next((z for z in range(p) if (z*z+39)%p==0),0)
    if (z*z+39)%p:return
    r,s=((-3+t)*pow(4,-1,p)%p for t in (z,-z))
    assert r!=1 and s!=1
    return r,s
def cuts(n,p,r,s):
    return (pow(3*(1+pow(2,n,p)),(p-1)//2,p)==p-1
            and pow((1-r)*(1-s)*(1-pow(r,n,p))*(1-pow(s,n,p)),(p-1)//2,p)==p-1)
D=8;U={1};P=[]
for q,w in zip((3,5,7,11,13,17,19),(2,5,7,14,12,2,1)):
    S={i*i%q for i in range(q)}
    U={n+j*D for n in U for j in range(q) if (n+j*D)%q in S}
    for d in range(2,min(100000,D)+1,2):
        if D%d:continue
        p=d*q+1
        z=admissible(p)
        if not z:continue
        V={n for n in U if not cuts(n,p,*z)}
        if len(V)<len(U):P.append((p,z))
        U=V
    D*=q
    assert len(U)==w
assert U=={1} and D==38798760 and len(P)==41
for p,(r,s) in P:
    assert (2*r*r+3*r+6)%p==0 and (2*s*s+3*s+6)%p==0 and r!=s
    assert D%(p-1)==0
    assert not cuts(1,p,r,s)
print(D,len(P),max(p for p,_ in P))
for q in range(23,1001,2):
    if not trial(q):continue
    T={i*i%q for i in range(q)}-{1}
    for d in range(2,10001,4):
        if D%d:continue
        p=d*q+1
        z=admissible(p)
        if not z:continue
        inv=pow(d,-1,q)
        V={s for s in T if not cuts(1+d*((s-1)*inv%q),p,*z)}
        if len(V)<len(T):P.append((p,z))
        T=V
        if not T:break
    assert not T
    D*=q
assert len(P)==2561 and max(p for p,z in P)==2578819 and len(str(D))==416
assert all(D%(p-1)==0 for p,z in P)
assert 2578819*7**128 < 8**128
assert 8*2**167*10**363<D
print(len(P),max(p for p,z in P),len(str(D)))
```
