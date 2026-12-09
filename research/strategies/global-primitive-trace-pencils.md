# A global primitive trace pencil and the entire pure ramification factor

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7564126246)),
#24/#131/#315/#396/#476/#478. Mathematical research, exploration.
The new step is an **integer content factorization for all odd degrees**.
It retains all mixed and prime-power conductors, and reduces the
pure ramified part of that factorization to a single rational
harmonic sum. It is not a proof of universal nonsquareness.

## Actual polynomials and exact content

Let \(n>1\) be odd, \(L=\operatorname{lcm}(1,\ldots,n)\),
\(A=L F_n\), \(m=(n+1)/2\), \(r=m-1\), \(Y=X+X^{-1}\),
\(U=X-X^{-1}\). Use the integral trace jet \(P,D\) of #478:
\[
 A+X^{2m}A(X^{-1})=X^mP(Y),\qquad
 X^{2m}A(X^{-1})-A=X^mU D(Y).
\]
Put \(\Psi_n=1+\cdots+X^{n-1}=X^rQ(Y)\); \(Q\) is monic
of degree \(r\), with factors \(\Phi_d^+\) for all \(1<d\mid n\).
Define two **integer polynomials**
\[
 B(Z)=\operatorname{Res}_Y\big(Q,P^2+(4-Y^2)Z D^2\big),
 \qquad C(T)=\operatorname{Res}_Y(Q,P+TD).
\]
Let \(\operatorname{cont}\) be the positive gcd of coefficients, and
let \(H=F_n(1)\) (including the constant 1). For every odd
\(p\mid n\), with \(a=v_p(n)\), define
\[
 \nu_p=\min\!\left(a,\max\!\left(0,
               \left\lfloor\frac{a+v_p(H)}2\right\rfloor\right)\right),
 \qquad R=\prod_{p\mid n}p^{\nu_p}.
\]
Then the exact global identity is
\[
 \boxed{\quad \operatorname{cont} B=(\operatorname{cont} C)^2 R.\quad}
\]
In particular \(R\mid n\) and it can be computed just from the
small divisor \(\gcd(n^2,\mathrm{num}(nH))\): take the square root
of its largest square divisor. This does not factor any cyclotomic
norm. Set \(B_0=B/\operatorname{cont}B\), primitive.

For an odd square \(n\), the original discriminant has the
squareclass of **\(R B_0(1)\)**. In fact
\(B(1)=2^{n-1}\operatorname{Res}(\Psi_n,A)\) by the exact
paired trace identity, and the remaining discriminant prefactor
\(n L^{1-n}\) is a rational square. Thus a hypothetical square
requires \(\operatorname{sf}(B_0(1))=\operatorname{sf}(R)\mid n\).
This is a complete normalization; in particular it does not
discard the possible overlap at \(p\mid n\). The two outer
coefficients \(B(0)\) and \([Z^r]B\) are respectively
\(\operatorname{Res}(Q,P)^2\) and \(n\operatorname{Res}(Q,D)^2\),
possibly zero. Here \(\prod_{Q(y)=0}(4-y^2)=n\), from evaluating
\(\Psi_n\) at \(1,-1\). Those two square endpoints alone say
nothing about \(B_0(1)\).

## Local proof, including the wild primes

For a prime \(w\) of \(K_d^+=\mathbb Q(\zeta_d+\zeta_d^{-1})\)
write \(f_w\) for its absolute residue degree, and at \(y=y_d\)
write \(u=v_w(P(y)),v=v_w(D(y)),e_w=v_w(y^2-4)\) with the
discrete valuation. In formulas with a zero value use \(\infty\).
Gauss valuations of polynomial products, applied in a splitting
completion and summed over all embeddings, give
\[
 \begin{split}
 v_p(\operatorname{cont} C)&=\sum_{d,w\mid p} f_w\min(u,v),\\
 v_p(\operatorname{cont} B)&=\sum_{d,w\mid p} f_w\min(2u,2v+e_w).
 \end{split}
\]
The residue-degree weight follows equally by taking norms of the
two coefficient ideals; no primality or factorization of their
rational norms is assumed. If the prime-to-\(p\) part of \(d\) is
\(>1\), the reduced \(\zeta_d\) has that same odd order, so
\((\zeta_d-\zeta_d^{-1})^2=y^2-4\) is a unit. This also covers
\(p=2\). Otherwise \(d=p^j\) with \(p\) odd. There is one prime
over \(p\), \(f_w=1\); \(y^2-4\) is a real local uniformizer
since \(y-2=(\zeta_d-1)^2/\zeta_d\), \(y+2\) is a unit, and
the complex-to-real ramification index is 2. Hence
\(\min(2u,2v+1)-2\min(u,v)=1\) iff \(v<u\). The two terms of
\(S=P^2-(y^2-4)D^2\) have different parity, so at this pure
conductor the odd indicator is also the exact parity of
\(v_p(\operatorname{Res}(\Phi_{p^j},A))\). At \(Z=1\) the
pure-conductor factor of the primitive pencil has **no residual
valuation at its own ramified prime**.

To count the indicators, let \(E_j=(p-1)p^{j-1}\) and use
\(t=\zeta_{p^j}-1\) with \(v(t)=1,\ v(p)=E_j\).
The actual identity-fibre Taylor expansion from #396 is
\[
 F_n(1+t)-H=\sum_{k=1}^n \binom nk\,t^k/k.
\]
The \(k\)-th term has valuation at least
\(E_j(a-2v_p(k))+k\). For \(b=v_p(k)\) the minimum lower
bound uses \(k=p^b\); the consecutive differences in \(b\)
are \((p-1)(p^b-2p^{j-1})\), strictly negative up to \(b=j-1\)
and positive afterwards. At \(k=p^j\) the bound is exact
because \(\binom{n-1}{p^j-1}\) is a \(p\)-unit by Lucas.
Thus the difference has valuation \(E_j(a-2j+1)+p^{j-1}\),
odd and different from the even multiple \(E_j v_p(H)\).
The odd indicator therefore is exactly
\([v_p(H)\ge a-2j+2]\). Counting this terminal interval
of \(1\le j\le a\) gives \(\nu_p\). This counting and the
global content identity are the new use of the identity-fibre
formula, not a new wild-fibre expansion.

## What remains after primitive normalization

At an odd prime where \(y^2-4\) is a unit, let \(a_w,b_w\)
be the two reciprocal depths if the complex-to-real quadratic
place splits. The local contribution to \(v_p(B_0(1))\) is
then \(f_w|a_w-b_w|\), because the min of the reciprocal
depths equals the trace jet content. At an inert place the
depths coincide and the primitive contribution is zero.
In the pure ramified case it is zero by the preceding section.
Even in a split place the absolute contribution is even if
\(f_w\) is even. At 2, \(A\) is a unit at every conductor,
as its mod-2 reduction is the single maximal-denominator
monomial; \(v_w(P^2-(y^2-4)D^2)=2v_w(2)\), and the
coefficient content has an even valuation, so \(v_2(B_0(1))\)
is even. The remaining square problem is precisely cancellation
of the primitive **imbalances**, not the common reciprocal
depth, with the small permitted ramified kernel \(R\).

There is also an exact dyadic refinement. Put
\(M=2^{\lfloor\log_2 n\rfloor}\) and \(d_0=\gcd(n,2M-1)\).
The two reciprocal inputs reduce at an \(n\)-th root to
\(X^M\) and \(X^{1-M}\). Thus \(P,D\) both vanish modulo 2
exactly at trace conductors \(d\mid 2M-1\), because
\(X-X^{-1}\) is a unit. Their minimum valuation is then
exactly 1 by \(P-UD=2X^{-m}A\). At each other conductor,
the two jet entries are units and \(S_Z\) modulo 2 is a
unit times \(1-Z\). At a conductor \(d\mid 2M-1\), division
by 4 first produces a primitive pencil whose value at \(Z=1\)
is a unit. Multiplicativity of Gauss valuation therefore gives
\[
 v_2(\operatorname{cont} C)=(d_0-1)/2,\qquad
 v_2(B_0(1))=n-d_0,\qquad
 \operatorname{ord}_{Z=1}(B_0\bmod2)=(n-d_0)/2 .
\]
This last multiplicity describes the entire primitive dyadic
root at \(Z=1\), not just its parity.

As a consequence if some \(\nu_p\) is odd and
\(\operatorname{ord}_\ell(p)\) is even for every other prime
\(\ell\mid n\), then \(p\) is an odd rational valuation witness:
every mixed or entirely tame conductor has an \(\ell\) factor,
hence an even absolute residue degree in its unramified part.
For a prime-power \(n\), \(R=1\) since the maximal denominator
term at the ramified prime is unique. No claim that the
Frobenius condition or \(R=1\) holds always.

## Arithmetic on the small ramified factor

Write \(n=p^a m_0\), \(p\nmid m_0\), and \(H_j=\sum_{i=1}^j 1/i\).
For \(a\ge2\) one has
\[
 p^aF_n(1)\equiv H_{m_0}\pmod{p^2}
 \quad\text{in }\mathbb Q_p.
\]
Indeed telescope \(p^aH_n=H_{m_0}+\sum_{\ell=1}^a p^\ell
\sum_{k\le m_0p^\ell,\ p\nmid k} 1/k\). For \(\ell\ge2\)
the summand is divisible by \(p^2\), and for \(\ell=1\)
each full residue block has reciprocal sum zero modulo \(p\).
The added constant \(p^a\) vanishes too. Therefore a nontrivial
\(p\)-part of \(R\) requires **\(v_p(H_{m_0})\ge2\)**, where
\(m_0\) is itself a square in the target. For \(p\ge5\), the same
congruence holds modulo \(p^3\) if \(a\ge3\): pairing \(k\)
with \(m_0p^\ell-k\) gives \(U_\ell\equiv
-(m_0p^\ell)/2\sum_{p\nmid k}k^{-2}\bmod p^{2\ell}\);
the inverse-square sum over a full unit system is zero
modulo \(p^\ell\) by multiplication by a unit whose square
is not 1 modulo \(p\). Hence \(v_p(U_\ell)\ge2\ell\).
In particular a fixed square \(m_0\) with \(v_p(H_{m_0})=2\)
would give exactly one deep pure-conductor layer for every
\(a\ge4\). If it also satisfies the indicated even-order sieve
on the other primes, this is an unconditional tower of
rational witnesses; no qualifying square is asserted here.

The harmonic restriction is certified without any bound on \(m_0\)
for all odd primes through 113 except 83 in the optional replay. We use
[Boyd's harmonic tree](https://projecteuclid.org/journals/experimental-mathematics/volume-3/issue-4/A-p-adic-study-of-the-partial-sums-of-the-harmonic/em/1048515811.full):
if \(H_{pk+r}\) is divisible by \(p\) and \(k>0\), then \(H_k\)
is divisible by \(p\), since \(H_{pk+r}-H_k/p\) is \(p\)-integral.
For each node retain its full residue precision (one digit is
lost at each division); the \(p\)-unit block sums use the exact
geometric reciprocal expansion modulo the remaining precision,
with power sums evaluated by telescoping. A closed frontier,
not a numerical bound on \(m_0\), certifies exhaustiveness.
For instance the closed 11-tree has 638 positive nodes, 60 of
valuation at least two, and no coprime odd square among those.
This certifies that no such prime contributes to \(R\) for
any odd square degree. It does not say \(v_p(\mathrm{disc})\)
is even, since \(B_0(1)\) can still contribute. No assertion is
made that the harmonic condition is impossible at all primes.

## Verification and first remaining obligation

The Python replay interpolates the exact integer pencils using
FLINT integer resultants and checks the content formula, the
outer coefficients and the original cyclotomic resultant
independently at eight odd degrees, including actual \(n=21\)
with \(R=3\) and Q3 squares \(25,49\). It checks pure-conductor
depth parity by direct resultant. Optional `--trees` verifies
the closed trees above. Commands:
`python3 Yamamura/Research/check_global_primitive_trace_pencils.py --trees`
and `python3 scripts/verify.py`.
Lean checks the valuation min, terminal counting and elementary
Taylor-weight inequalities, not the number-field derivation.

The missing proof is to force an odd primitive imbalance that
survives the other conductors, or contradict the equality of
the primitive squarefree kernel with the ramified kernel.
The explicit denominator and reciprocal cancellations have
already been removed by the normalization.

## Lean verification status

`Yamamura.Research.GlobalPrimitiveTracePencils` compiles under Lean 4.36 and is kernel-checked: unramified content `min(2a)(2b) = 2min` and ramified content `min(2a)(2b+1) = 2min + [b<a]` — the content factorization parity core, deep-layer cutoffs, and strict Taylor weight layer inequalities `p^j < 2(p−1)p^(j−1)+p^t` and `2(p−1)b+p < p^(b+1)`. Registered as graph node `global-primitive-trace-pencils-input`. Cyclotomic norm proofs remain unformalized.
