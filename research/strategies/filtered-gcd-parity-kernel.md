# Lean kernel for filtered gcd cuts

Refs [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871), [#260](https://github.com/porarrirr/yamamura-conjecture/pull/260), and the existing `ResidualParity`. This adds an independently replayable Lean kernel for the primewise common-depth cut; the mathematical character filter itself is prior work in #260.

For positive integer packets $U,V,C$, if $v_p(C)$ is even, then $v_p(UVC)$ is odd exactly when at least one of $U/\gcd(U,V)$ and $V/\gcd(U,V)$ has odd $p$-valuation. In particular if $UVC$ is square then both coordinate parities must equal the parity of the common depth at every such prime. Lean 4.36.0 verifies both formulations. The local project unit tests and the ordinary `python3 scripts/verify.py` (including kernel replay) passed with the module added. This does not change the fixed target or claim a formal proof of the character filter.

## Application at a prescribed integer root

Fix $n=(mq)^2$, odd $m>1$, $q>m^2$ prime. Split the $q$-free conductors $d\mid m^2,d>1$ into packets $U,V$ and form the remaining product $C$ from $q$-bearing conductors. At any rational $p$ with $(p/q)=-1$, all factors in $C$ have even depth: their residue degrees are divisible by the even number $\operatorname{ord}_q(p)$ in the cyclotomic subfield. This includes $p$ ramified at the other conductor, since $p\ne q$. If $q\nmid UV$, the necessary test for a square full product is therefore
$$
(U/q)=(V/q)=(\gcd(U,V)/q).
$$
In particular one may use GCD and modular exponentiation at the prescribed $q$ without factoring either packet. Individual local nonsquares $U,V$ at $q$ can force a nonzero mismatch even when their product is locally square there.

For $m=3$ the residues of $U=R_3$, $V=R_9$ have the characters of the fixed resultants
$$
3109591=\operatorname{Res}(\Phi_3,2520H_9),\qquad
98481394090065580021=\operatorname{Res}(\Phi_9,2520H_9).
$$
This follows from the reduction at $q$ to $H_9(X^{q^2})$ times a unit, followed by a Frobenius permutation of the tame roots. These two fixed integers, as well as $H_9(1)$, were checked exactly; $2520H_9(1)=7129$. At $q=109,311$ the actual packets both have negative character, but are relatively prime; exact FLINT resultants therefore reject the square at these prescribed degrees (already covered elsewhere). This does not prove a uniform statement about the actual gcds. In particular the necessary character of the gcd is not a consequence of the two fixed residues alone.

### Replay of the two exact controls

Python with python-flint 0.9.0 and SymPy 1.14.0:

```python
from math import lcm
from sympy import cyclotomic_poly, primerange
from flint import fmpz, fmpz_poly

def check(q):
    n=9*q*q
    L=fmpz(1)
    for p in primerange(2,n+1):
        M=int(p)
        while M<=n//p:
            M*=p
        L*=M
    h=[fmpz(0)]*9
    h[0]=L
    for j in range(1,n+1):
        h[j%9]+=L//j
    A=fmpz_poly(h)
    U,V=[abs(fmpz_poly([int(x) for x in cyclotomic_poly(d,polys=True)
                        .all_coeffs()[::-1]]).resultant(A)) for d in (3,9)]
    assert U.gcd(V)==1
    assert all(pow(int(x%q),(q-1)//2,q)==q-1 for x in (U,V))
    print(q,n,U.bit_length(),V.bit_length())
for q in (109,311):check(q)
```
