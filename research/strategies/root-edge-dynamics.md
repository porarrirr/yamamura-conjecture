# Two coupled Frobenius powers below degree, just above the odd square root

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1)
([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7635598245)),
[#657](https://github.com/porarrirr/yamamura-conjecture/pull/657) (short
reciprocal projection above degree), [#670](https://github.com/porarrirr/yamamura-conjecture/pull/670)
(below-degree capacity), and [#680](https://github.com/porarrirr/yamamura-conjecture/pull/680)
(terminal band). Mathematical research, outside the selected proof
graph; fixed target, endpoint, route, verifier and toolchain unchanged.

## Uniform fixed-offset theorem

Let \(c\ge2\) be even, \(p>c^2\) prime, and \(N=(p-c)^2\).
Then \(p<N<p^2\), \(p\nmid N\), and \(\lfloor N/p\rfloor=p-2c\).
Write \(k=2c-1\), \(H_b(X)=\sum_{i=1}^bX^i/i\).
The leading reduction of \(pF_N\) is \(H_{p-2c}(X^p)\). We
study actual leading reciprocal collisions: \(x\ne1\), \(x^N=1\),
and \(H_{p-2c}(x)=H_{p-2c}(x^{-1})=0\) in \(\overline{\mathbf F}_p\).
Frobenius preserves these conditions, so evaluating \(H_{p-2c}\) at
\(x\) instead of \(x^p\) has no effect.

For every fixed \(c\), these collisions occur at **only finitely
many primes**, with an explicit arithmetic overlist of conductors
and a height bound on the primes. At \(c=2\), the finite elimination
below rules them out at **every odd prime \(p\ge5\)**. This does not
rule out isolated nonreciprocal zeros or control the regular angular
sign. In particular no result is claimed about all prescribed
\(N\) admitting a prime in the relevant window.

## The second Frobenius cuts the degree

Put \(L_j=\sum_{i=1}^j X^i/i\). The finite log satisfies
\(L_{p-1}(X^{-1})=-X^{-p}L_{p-1}(X)\) modulo \(p\), by reindexing.
Here \(H_{p-2c}(x)=L_{p-1}(x)+x^p L_k(x^{-1})\), since the missing
terms have indices \(p-i\) with \(1\le i\le k\). Thus a pair forces
\[
                   L_k(x)+x^p L_k(x^{-1})=0.                  \tag{1}
\]
Scale by \(L=\operatorname{lcm}(1,\ldots,k)\) and set
\[
  P(X)=L\sum_{i=1}^k X^{i-1}/i,\qquad Q(X)=X^{k-1}P(X^{-1}).
\]
Off the separate case \(P(x)=Q(x)=0\), (1) is
\[
  x^p=R(x)=\frac{-x^{2c}P(x)}{Q(x)},\qquad
  y=x^{p-c}=\frac{-x^c P(x)}{Q(x)} .
\]
Because \(x^{(p-c)^2}=1\), **also \(y^p=y^c\)**. Apply Frobenius to
\(yQ(x)=-x^cP(x)\), substitute \(x^p=x^c y\), and divide by
\(y^c\). This yields the second constraint
\[
                            x^{c^2}P(R(x))+Q(R(x))=0.           \tag{2}
\]
With \(U=-X^{2c}P(X)\), \(V=Q(X)\), use \(P_h(U,V)=V^{k-1}P(U/V)\)
and \(Q_h\) similarly. Thus \(x\) is a root of the single fixed
polynomial
\[
                    K_c(X)=X^{c^2}P_h(U,V)+Q_h(U,V).
\]
Its degree is \(c^2+2k(k-1)\), also modulo \(p>c^2\): the leading
term comes only from the first summand, and its coefficient is a
signed power of \(L/k\). It is reciprocal: under \(X\mapsto X^{-1}\),
\((U,V)\mapsto-X^{-2k}(V,U)\), and \(k-1\) is even. Consequently
the trace \(T=x+x^{-1}\) is a root of a nonzero polynomial of degree
\[
                         C=c^2/2+k(k-1).
\]
The trace field degree \(m\) is the least \(m\ge1\) such that
\(x^{p^m}=x^\sigma\), \(\sigma\in\{1,-1\}\), since a trace fibre
consists of \(x,x^{-1}\). Hence \(m\le C\); in the separate \(P=Q=0\)
case the absolute degree is already at most \(k-1<C\).
For \(d=\operatorname{ord}(x)>1\), we deduce
\[
                         d\mid(c^m-\sigma)^2.                 \tag{3}
\]
Indeed \(p^m-c^m\) is a multiple of \(p-c\) and \(d\mid(p-c)^2\).
This is a finite conductor list for any prescribed offset, regardless
of the square root and the residue degree at an unknown prime.

To finish finiteness over the primes, fix a conductor \(d\) in (3)
and \(j=p\bmod d\). The short expression in (1) is \(L_k(x)+
x^jL_k(x^{-1})\). It is **nonzero in characteristic zero** at every
odd primitive \(d\)-th root \(\zeta\): choose an odd prime
\(\ell\in(k/2,k]\) by Bertrand's postulate. After multiplication by
\(L\) and reduction at a prime above \(\ell\), only the term \(i=\ell\)
remains, proportional to \(\overline\zeta^\ell+
\overline\zeta^{j-\ell}\). It cannot vanish, since the reduced root
has odd order and \(\ell\) is odd. This argument still works when
\(\ell\mid d\). After multiplying by \(\zeta^{-j/2}\) (half-exponent
in the odd torsion group), the integral short expression lies in the
real cyclotomic field. Its conjugates have absolute value at most
\(B=2L\sum_{i=1}^k1/i\). An actual trace orbit of degree \(m\) at \(p\)
contributes at least \(m\) to the prime valuation of its nonzero
integer norm. Therefore \(p^m\le B^{\varphi(d)/2}\), a height bound
on primes in the finite conductor list. The argument also covers the
\(P=Q=0\) branch. The explicit resultant certificate below is much
sharper than using this height bound numerically.

## Exact exclusion at offset two

Here \(k=3\), \(P=6+3X+2X^2\), \(Q=2+3X+6X^2\),
and \(P-Q=4(1-X^2)\). The simultaneous-zero branch is impossible
at odd torsion \(x\ne1\) in odd characteristic. The degree-sixteen
polynomial satisfies \(K_2(x)=x^8 J(x+x^{-1})\) with
\[
 J(T)=8T^8+24T^7+2T^6-96T^5-176T^4-24T^3+277T^2+336T+262 .
\]
In particular \(1\le m\le8\). Iterate the two power equations
\(x^p=x^2y,\ y^p=y^2\) to obtain
\(x^{p^m}=x^{2^m}y^{m\,2^{m-1}}\) and \(y^{p^m}=y^{2^m}\).
Put \(e=2^m-\sigma>0\), \(h=m\,2^{m-1}\). A candidate satisfies
both \(y^e=1\) and \(x^e y^h=1\).

Use \(W=8X\) and the integer monic polynomial
\(K_\ast(W)=8^{15}K_2(W/8)\). Let \(A(W)=8^4[-X^2P(X)]_{X=W/8}\)
and \(B(W)=8^4Q(W/8)\); then \(y=A(W)/B(W)\) in the target field.
For each of the sixteen signed returns, form
\[
 C_{m,\sigma}= A^e-B^e,\qquad
 D_{m,\sigma}= W^eA^h-8^e B^h.
\]
The candidate prime divides the gcd of the two integer resultants of
\(K_\ast\) with \(C_{m,\sigma},D_{m,\sigma}\). Exponentiate by squaring
modulo the monic \(K_\ast\) before the resultant to keep every
polynomial degree below sixteen. The exact gcds are all nonzero;
their odd prime factors in union are **5, 7, 11, 107, 613**. The
replay checks the full prime-power decomposition in every row,
not a cutoff in candidate primes. Direct stationary gcds at these
five primes are all 1 after removing \(x=1\); there is no reciprocal
collision at any exceptional prime either. No giant degree-\(N\)
resultant is required for the uniform theorem.

As a corollary when \(s=p-2\) is an odd prime and
\(\operatorname{ord}_s(2)\) is even, both conductor-\(s\) and
conductor-\(s^2\) orbits already contain their inverse (unit groups
modulo odd prime powers are cyclic). The entire \(p\)-normalized
discriminant product is then a unit. More generally a nonidentity
stationary orbit in this offset has absolute degree at least
three: degree one would give \(d\mid(p-1),(p-2)^2\), impossible;
degree two gives every prime divisor of \(d\) dividing \(2^2-1=3\),
so \(d\) is an odd prime power and the orbit is inverse-stable,
again excluded.

## Actual full units and remaining gap

At each of the following strict-Q3 values the complete normalized
unit, not just one orbit or one conductor, is checked by both a
literal modular resultant and a short geometric reduction:

| \(s\) | \(p=s+2\) | normalized critical product mod \(p\) | quadratic sign |
|---:|---:|---:|:---|
| 5 | 7 | 3 | − |
| 29 | 31 | 14 | + |
| 59 | 61 | 11 | − |
| 165 | 167 | 55 | − |
| 227 | 229 | 200 | − |
| 461 | 463 | 8 | + |

The prime factor \(N=s^2\) in the discriminant is a unit square
here and \(N-1\) is even. Thus the negative rows give actual
non-square discriminants and the positive rows demonstrate the
angular gap in the support criterion. In the negative rows there
are also infinite strict-Q3 recurrences under \(N\mapsto N p^{2j}\).
This assertion uses only leading reduction, not tame lifting in a
wild extension: the top band \(b=p-4\) stays fixed and
\(S_{N p^{2j}}\equiv S_N^{p^{2j}}(X-1)^{p^{2j}-1}\bmod p\), where
\(S_N=1+X+\cdots+X^{N-1}\). The old nonzero unit is raised to an odd
power and \(H_b(1)\ne0\bmod p\) is raised to an even power. Irrational
rotation by \(2\log_2 p\) yields infinitely many Q3 returns.

## Three odd valuations at larger offsets

The main theorem is about reciprocal pairs; actual single
stationary roots can survive in larger-offset bands. Three
strict-Q3 examples have exactly one split singular point, certified
by the full gcd with (X^N-1) after removing (X-1):

| (c) | (p) | (N) | residue root | second digit of (pF_N) at the root |
|---:|---:|---:|---:|---:|
| 22 | 937 | 837225 | 322 | 739 |
| 16 | 1801 | 3186225 | 600 | 209 |
| 4 | 3727 | 13860729 | 911 | 2638 |

The reciprocals are not singular. Each second digit is nonzero,
so the full normalized product has valuation one. To reproduce
with the literal expression, write (N=bp+t) and evaluate at the
Teichmüller lift of the root; the checker independently verifies the
whole lifted critical value modulo (p^2). One can also group the
indices (j=kp+i) with (1le i<p). For a split Teichmüller lift
(z), the contribution to the divided digit from those terms is
[
 left(sum_{j=0}^{b-1}z^j
ight)L_{p-1}(z)+z^b L_t(z)pmod p.
]
The terms divisible by (p) give (H_b(z)); there is a further
constant (p). This yields exactly the three table entries.

These also give tame infinite Q3 subsequences (no singular wild
inflation needed). Keep (p,b,t) fixed at the two leading base-(p)
digits as the height (age2) varies, and preserve root eligibility
by taking (s) congruent to its anchor modulo
(2p,operatorname{lcm}_{1le ile b}(p^i-1)).
The same two-digit grouping for (p^aF_{s^2}) applies after
decimation by (p^{a-1}); the constant term (p^a) now vanishes.
The stable digits are thus 738, 208 and 2637, all nonzero.
Irrational rotation of (alog_2p) places the narrow
([b+t/p,b+(t+1)/p)) box after scaling by (p^a) in strict Q3
infinitely often. The corresponding root intervals grow without
bound and contain the chosen congruence class eventually.

Replay:
- `python3 Yamamura/Research/check_root_edge_dynamics.py` (Python
  3.12.16, FLINT 0.9.0, SymPy 1.14.0).
- `python3 -m unittest discover -s tests` and
  `python3 scripts/verify.py`.

Lean checks the coupled power identities, elimination algebra and
explicit trace identity for \(c=2\), the common-denominator
exclusion and anchor arithmetic. The finite-log and cyclotomic
linkages are written proofs; the exact integer resultants and full
units are external arithmetic replays. The first unresolved goal
is a uniform full-discriminant witness for every prescribed
strict-Q3 odd square, not merely reciprocal support exclusion at
a prime that may not exist for that degree.
