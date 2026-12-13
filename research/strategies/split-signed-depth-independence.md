# Signed-depth independence at completely split primes

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870). This result uses the **actual** harmonic coefficients, requires no square assumption, and addresses exact depth rather than parity. It is independent of the dyadic quarter.

## Statement

Let $q\ge5$ be prime, $n=q^2$, $L=\operatorname{lcm}(1,\ldots,n)$, $A=LF_n$, $Z=\zeta_{q^2}$, $z=Z^q$, $K=\mathbf Q(Z)$, $E=\mathbf Q(z)$. Set $a=A(z)$ and $b=N_{K/E}A(Z)$. For a prime ideal $\mathfrak p$ in $E$, write
$$
s_{\mathfrak p}(u)=v_{\mathfrak p}(u)-v_{\overline{\mathfrak p}}(u).
$$
Restrict these vectors to prime ideals over rational primes completely split in $E$. For every $t\in(\mathbf Z/q)^\times$, the vectors $s(a)$ and $s(\sigma_t b)$ are linearly independent over $\mathbf Q$, where $\sigma_t(z)=z^t$.

More generally let $U,V\in\mathbf Z[\operatorname{Gal}(E/\mathbf Q)]$ act multiplicatively on elements, and put $\lambda_1(\sum m_t\sigma_t)=\sum t m_t\bmod q$. If the signed vector of $a^U b^V$ is zero at all completely split primes, then $\lambda_1(U)=\lambda_1(V)=0$.

## Two tests on the same global unit

For every prime divisor $r$ of $q-1$, choose a multiplier $u_r$ of order $r$ modulo $q$ and put
$$
\Delta=\prod_{r\mid q-1,\ r\ \mathrm{prime}}(1-\sigma_{u_r}),\qquad
\gamma=\prod_r(1-u_r)\ne0\bmod q.
$$
Each rational prime not completely split and not equal to $q$ has nontrivial cyclic decomposition group, containing one of the $\sigma_{u_r}$, so $\Delta$ kills its valuation vector. The unique prime over $q$ is fixed. The factor for $r=2$ is $1-\sigma_{-1}$, so on a completely split prime the signed-depth hypothesis also kills the contribution. Thus $w=(a^U b^V)^\Delta$ is a global unit. Because $\Delta$ has a conjugation-difference factor, $w$ has absolute value 1 in every embedding, hence is a root of unity.

Write $c=L/q^2$ and $H(X)=\sum_{j=1}^{q-1}X^j/j$. With $B(X)=\sum_{1\le j<q^2,\ q\nmid j}X^j/j$ the exact normalized expression is
$$
A(X)/c=q^2+X^{q^2}+qH(X^q)+q^2B(X).
$$
At $z$, $B(z)\equiv0\bmod q$ by grouping each denominator class $r+qj$; it is $q$ terms congruent to $1/r$. Consequently $a/c$ is a rational unit modulo $q^3$. In the upper field the relative trace of $B(Z)$ vanishes, since none of its exponents is divisible by $q$. On expanding the norm modulo $q^3$,
$$
 b/c^q\equiv (1+q^2+qH(z))^q\equiv1+q^2H(z)\pmod {q^3}.
$$
These computations use only the actual denominators; compare the earlier relative-norm calculations in [#370](https://github.com/porarrirr/yamamura-conjecture/pull/370).

In particular $w\equiv1\bmod q\mathcal O_E$, by the zero augmentation of $\Delta$. Of the roots of unity $\mu_{2q}$ in $E$, only 1 has that congruence: $1-z^j$ for $q\nmid j$ has valuation 1 in the uniformizer $z-1$, whereas $q$ has valuation $q-1$. So $w=1$. Modulo $q$, reindexing $H(z)$ gives $\sigma_t H(z)=tH(z)$ and $H(z)\ne0$ (its coefficient of $z-1$ is $q-1$). In the congruence for $w$ modulo $q^3$, the lower scalar part disappears and the upper part gives $q^2\gamma\lambda_1(V)H(z)$. Thus $\lambda_1(V)=0$.

Now use any auxiliary prime $p$ with $q^2/2<p<q^2$, which exists by Bertrand's postulate. It is **not** a claimed witness prime. The only coefficient of $A$ surviving modulo $p$ is the degree-$p$ coefficient, $L/p$. Therefore
$$
a\equiv(L/p)z^p,\qquad b\equiv(L/p)^q z^p\pmod{p\mathcal O_E};
$$
the second congruence uses $N_{K/E} Z=z$ for odd $q$. Again the scalars disappear and $w=1$ gives
$$ z^{p\gamma(\lambda_1(U)+\lambda_1(V))}=1\pmod{p\mathcal O_E}. $$
The image of $z$ at primes over $p$ has order $q$ since $p\ne q$. This proves $\lambda_1(U)=0$. In a rational relation between the two claimed vectors choose relatively prime integer coefficients $u,v$; applied to $U=u,V=v\sigma_t$, the result forces $q\mid u,v$, a contradiction.

## Consequences and limits

* Each conductor has an actual completely split contribution in $E$ with nonzero signed depth; moreover no single alignment and scaling can explain **all** of the split signed depths. Arbitrary nonsplit contributions and conjugation-symmetric differences are allowed in the test.
* The upper contribution at such a rational prime in fact splits in $K$: for $p\equiv1\bmod q$, relative degree $q$ is excluded by the [relative-order argument of #811/#866](https://github.com/porarrirr/yamamura-conjecture/pull/811). Briefly, for $p<n$ the leading reduction of $A$ is a nonzero polynomial of degree $<q$ in $X^p$. For $p>n$ with relative degree $q$, writing $x=Z^q$ in the residue field forces $\sum_{j=0}^{q-1}x^j/(qj+s)=0$ for $s=1,\ldots,q-1$ if $F_n$ vanishes. Clearing denominators gives a polynomial of degree at most $q-2$ with nonzero value at zero. In both cases this is impossible. Thus an upper prime with nonzero signed depth exists above $q^2$.
* In particular, if all split asymmetry were confined to a single rational prime with one lower and one upper active place, then an orientation would make the two vectors proportional (even if their depths differ). The theorem rules that out. It does not by itself force an odd rational valuation: an even signed discrepancy can meet the new requirement. The faithful-component argument below does force two distinct rational primes in the union of the supports.

This is a paper proof. The next separate obligation is to turn the signed-depth independence into a parity or angular obstruction for the true polynomial, without requiring equality of exact depths. Lean verification of the theorem has not been run.

## Prime-power degrees

The same mechanism applies at $n=q^e$ for $q\ge5,\ e\ge2$. For $1\le j\le e$ put $y=\zeta_{q^j}$ and $b_j=N_{\mathbf Q(y)/E}A(y)$. After normalization by a rational $q$-unit, its first nonscalar term is
$$
b_j^{\mathrm{norm}}\equiv1+q^{2e-j}H(z)\pmod{q^{2e-j+1}}.
$$
Here is a derivation that does not presume the first nonscalar term persists under a norm. Put $s=e-j$ and fold $q^e F_n(y)$ by the exponent modulo $q^j$. The zero class is $C_j=q^e+q^s\sum_{\ell=1}^{q^s}1/\ell\equiv1\bmod q$. For a nonzero class $r=q^a u$ with $q\nmid u$, its coefficient is
$$
q^{e-a}\sum_{t=0}^{q^s-1}(u+q^{j-a}t)^{-1}\equiv q^{e-a+s}/u\pmod{q^{e-a+s+1}}.
$$
For $s>0$, expand geometrically. The first power sum is divisible by $q^s$ (as $q$ is odd) and every higher power sum by $q^{s-1}$, by induction on $s$ using residue blocks. For $s=0$ the assertion is exact. Only $a=j-1$ contributes at depth $2s+1$; after dividing by $C_j$ this term is $q^{2s+1}H(z)$. The relative trace on the integer ring maps into $q^{j-1}\mathcal O_E$, by its action on monomials. Apply the $q$-adic logarithm, take the relative trace, and exponentiate to obtain the displayed term at depth $2s+j=2e-j$.

Every $b_j$ reduces at an auxiliary $n/2<p<n$ to $(L/p)^{q^{j-1}} z^p$. Thus any two distinct layers, with arbitrary orientations, have linearly independent split signed-depth vectors by the same two tests: a primitive relation of two integers first forces the coefficient at the higher layer to vanish modulo $q$, then the auxiliary prime forces the other coefficient to vanish. For any number of layers an integral relation is impossible if the coefficient at the highest layer used is nonzero modulo $q$ (the unique leading ramified term). In particular, for fixed orientations the weighted sums with all coefficients in $\{0,\ldots,q-1\}$ are distinct as exact signed-depth vectors. This last statement is **not** independence after reducing the depth vectors modulo 2.

```python
def convolution(a, b, m):
    n = len(a)
    c = [0]*n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    c[(i+j) % n] += x*y
    return [x % m for x in c]

def reduce_phi(a, q, m):
    a = list(a)
    s = len(a)//q
    for r in range(s):
        t = a[r+(q-1)*s]
        for j in range(q):
            a[r+j*s] = (a[r+j*s]-t) % m
    return a

def conjugate(a, t):
    b = [0]*len(a)
    for i, v in enumerate(a):
        b[i*t % len(a)] = v
    return b

def check(q, e, j):
    n, d, s = q**e, q**j, q**(j-1)
    m = q**(2*e-j+1)
    w = [n]+[0]*(d-1)
    for k in range(1,n+1):
        a, v = k, n
        while a % q == 0:
            a //= q
            v //= q
        w[k%d] = (w[k%d] + v*pow(a,-1,m)) % m
    C = w[0]
    N = [1]+[0]*(d-1)
    for k in range(s):
        N = reduce_phi(convolution(N,conjugate(w,1+q*k),m),q,m)
    assert not any(a for i,a in enumerate(N) if i%s)
    unit = pow(C,-s,m)
    H = reduce_phi([0]+[pow(k,-1,m) for k in range(1,q)],q,m)
    predicted = [(int(i==0)+q**(2*e-j)*v)%m for i,v in enumerate(H)]
    assert [v*unit%m for v in N[::s]] == predicted
    print(q,e,j,'OK')

for q,e in ((5,2),(7,2),(11,2),(5,3),(7,3)):
    for j in range(1,e+1):
        check(q,e,j)
```

## Faithful rows force two distinct rational primes

The preceding conclusion can be strengthened without refining either local test. Let $g$ generate $(\mathbf Z/q)^\times$, $\xi=\zeta_{q-1}$, and $F=\mathbf Q(\xi)$. At each completely split rational prime $p$ choose one prime $P$ of $E$ above it and encode its contribution from $u$ by the faithful row
$$
R_p(u)=\sum_{i=0}^{q-2}v_{\sigma_g^i P}(u)\xi^i.
$$
Changing $P$ rotates both rows by the same power of $\xi$, so dependence is unaffected. Also $R_p(\sigma_g u)=\xi R_p(u)$, and the signed row corresponds to multiplication by $1-\xi^{(q-1)/2}=2$. Thus over $F$ raw and signed faithful rows are equivalent.

The two column vectors $(R_p(a))_p$, $(R_p(b))_p$ are linearly independent over $F$. Otherwise choose a dependence with coefficients $\alpha,\beta\in\mathcal O_F$, at least one a unit at $\mathfrak q=(q,\xi-g)$. To arrange this, normalize at that local valuation, then clear remaining denominators by an element of $\mathcal O_F\setminus\mathfrak q$. Lift them to $U,V$ in the integral group ring via $\sigma_g\mapsto\xi$; their reductions at $\mathfrak q$ are exactly $\lambda_1(U),\lambda_1(V)$. The operator $\Delta$ has support only at faithful characters, because every nonfaithful character kills some subgroup of prime order. Hence the valuation vector of $(a^U b^V)^\Delta$ is zero at every completely split prime by the hypothesized dependence, and is zero at every other prime by the decomposition-group argument. It follows that this element is the same kind of global unit as before. The two local tests force both reductions to vanish, contradiction.

In particular the matrix of rows has rank two, so **at least two distinct completely split rational primes in $E$ have nonzero contributing rows**, unconditionally. These are primes in the union of lower and upper support; neither both being upper, both being shared, nor any odd rational valuation is asserted. The same proof works for any pair of layers at prime-power degree. Over $\mathbf Q$, the span of all conjugates of the two columns on this faithful component has dimension $2\varphi(q-1)$.

Choose two rows with nonzero determinant. One of its two products is nonzero, so after ordering them one prime divides the actual lower factor and the other divides the actual upper factor. The latter splits completely in $K$ by the relative-degree exclusion above, hence exceeds $q^2$. This supplies distinct lower and upper primes, not two primes common to both layers.

There is also a lattice proof of the two-prime conclusion, independently of the localization step. Let $M$ be the integral group-ring span of $s(a),s(b)$ on split coordinates. It is a free abelian subgroup of finitely many rational-prime blocks. The two local tests make
$$
M/qM\longrightarrow\mathbf F_q^2,\qquad
U s(a)+V s(b)\longmapsto(\lambda_1(U),\lambda_1(V))
$$
a well-defined surjection equivariant for $\sigma_g$, which acts by $g$ on the target. Consequently the characteristic polynomial of $\sigma_g$ on $M$ has $(X-g)^2$ as a factor modulo $q$. The split-coordinate action of $\sigma_g$ on each rational-prime block has characteristic polynomial $X^{q-1}-1$, squarefree modulo $q$; the characteristic polynomial on $M$ divides the ambient one over $\mathbf Z$ by rational invariance and Gauss's lemma. Therefore one block cannot suffice. Only $\Phi_{q-1}$ can contain the primitive character $g$ after reduction, also giving the faithful dimension lower bound $2\varphi(q-1)$. No assumption that $M/qM$ injects into the reduced ambient lattice is used.
