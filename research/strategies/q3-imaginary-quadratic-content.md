# Signed imaginary-quadratic content for Q3 prime powers

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7563414056)),
#465, #472, #474, #475. Mathematical research, exploration.

For \(n=q^{2h}\) with \(q\equiv3\bmod4\) prime, \(h\ge1\), in
\((3/2)2^k\le n<(7/4)2^k\), there is an exact content reduction
in the **imaginary** quadratic subfield. The actual content
has to satisfy a new Jacobi sign if the discriminant is square.
The proof covers \(q=3\) as well as every larger \(q\equiv3\bmod4\).

## Actual quadratic norm and its primitive part

Put \(M=2^{\lfloor\log_2n\rfloor}\),
\(L=\operatorname{lcm}(1,\ldots,n)\),
\(E=\mathbb Q(\sqrt{-q})\), and set
\[
T=\prod_{j=1}^{2h}
 N_{\mathbb Q(\zeta_{q^j})/E}\big(\zeta_{q^j}^{-M} L F_n(\zeta_{q^j})\big).
\]
Each root-of-unity twist has odd order and is a square;
in fact its absolute norm is 1. No rational scalar factor has
been omitted. Since \(F_n'=(X^n-1)/(X-1)\), its critical-value
resultant gives
\(\mathrm{disc}(F_n)=n L^{1-n}N_{E/\mathbb Q}(T)\)
for odd square \(n\), which has the same squareclass.
Write \(\omega=(1+\sqrt{-q})/2,\ T=a+b\omega,\ g=\gcd(a,b)>0\).
We use the **actual** integral coefficients; the content is
the maximal positive rational integer dividing \(T\) in
\(\mathcal O_E\). The norm of \(a+b\omega\) is
\(a^2+ab+(q+1)b^2/4\).

There is an equivalence
\[
 N_{E/\mathbb Q}(T)\in\mathbb Q^{\times2}
 \quad\Longleftrightarrow\quad T/g=\epsilon U^2
 \quad(\epsilon=\pm1,\ U\in\mathcal O_E).
\]
For a proof, \(T/g\) is primitive. No inert prime divides it
because that prime ideal is the rational prime ideal; over a
split prime, at most one of the two places divides it. Thus a
square norm forces each valuation even at split and ramified
places (residue degree one). Its ideal is a square. Gauss
genus theory gives odd class number for negative prime
discriminant \(-q\) (one prime-discriminant factor; see the
genus-theory discussion in
[Stevenhagen](https://doi.org/10.1017/S0305004121000335)).
The square root ideal is principal, and the unit squareclasses
are represented by \(\pm1\): the exceptional units at \(q=3\)
form the group of sixth roots of unity, whose odd-order
subgroup is squares. Conversely the norm of a sign is 1.

## Modulo 8: an exact rational digit despite the imaginary push

Observe \(M\ge 8\) in the stated prime-power Q3 setting.
Write \(z=\zeta_{q^j}^{M/4}\), a primitive \(q^j\)-th root.
After factoring out the odd scalar \(L/M\), the twisted
harmonic value is, modulo 8,
\[
 1+2f(z)+4u(z),\quad
 f(z)=z^{-2}-z^2,\qquad u(z)=z^{-3}+z^{-1}+z .
\]
These are exactly the terms with exponents \(M/4,M/2,
3M/4,M,5M/4,3M/2\); all other denominators contribute zero
modulo 8 to \(M F_n\). The scalar \(L/M\) has total relative
exponent \(\sum_{j=1}^{2h}\varphi(q^j)/2=(n-1)/2\), which is
even, so its total contribution is 1 modulo 8.

Let \(H_j\) be the subgroup of quadratic residues modulo \(q\)
pulled back to \((\mathbb Z/q^j)^\times\). In the relative
norm of \(1+2f+4u\), write \(S_f,S_u,S_{f^2}\) for the exact
traces under \(H_j\). Then modulo 8 the norm is
\[
 1+2S_f+4(S_u+B),\qquad
 B=\sum_{i<l} f(z^{h_i})f(z^{h_l})
   =(S_f^2-S_{f^2})/2 .
\]
The division by 2 here is an identity in characteristic zero,
before taking any residues.

For \(q>3\) and \(j\ge2\), the last order-\(q\) layer
kills every exponent \(\pm1,\pm2,\pm3,\pm4\), so
\(S_f=S_u=0,\ S_{f^2}=-2|H_j|\). Since \(|H_j|\) is odd,
the norm contributes 5. For \(j=1\), write
\(\delta_z=\sum_{v\bmod q}(\frac{v}{q})z^v\), so
\(\delta_z^2=-q\) and
\[
 \sum_{v\in H_1}z^{ev}
   =(-1+(\tfrac{e}{q})\delta_z)/2 \quad(q\nmid e).
\]
Here \(S_f=-(\frac{2}{q})\delta_z\), \(S_{f^2}=-q\), so \(B=0\).
Also \(S_u=(-3-(\frac{3}{q})\delta_z)/2\). Consequently the
first factor is
\(-5-2((\frac2q)+(\frac3q))\delta_z\) modulo 8. There are
\(2h-1\) higher factors equal to 5. Since
\(\delta_z=\pm(2\omega-1)\), \(4\delta_z\equiv4\bmod8\).
Therefore \(T\equiv3\bmod8\) if the two symbols agree
(\(q\equiv19,23\bmod24\)), and \(T\equiv7\bmod8\) otherwise
(\(q\equiv7,11\bmod24\)).

For \(q=3\), the trace of \(z^e\) under \(H_j\) is zero unless
\(3^{j-1}\mid e\), in which case it is \(3^{j-1}z^e\). For
\(j\ge3\) the same norm argument contributes 5, now with an
even number of such factors. At \(j=2\) exactly the exponent
\(-3\) in \(u\) survives; putting
\(\xi=\zeta_3^{M/4}\), the factor is \(5+4\xi^{-1}\).
At \(j=1\), \(u(\xi)=0\) and
\(1+2f(\xi)=3+4\xi\), since
\(\xi^{-1}=-1-\xi\). Multiplying the two gives
\((3+4\xi)(1-4\xi)\equiv3\bmod8\).
Thus also for \(q=3\), \(T\equiv3\bmod8\).
In every case \(T\equiv3\bmod4\) in \(\mathcal O_E\).

## Sign at the unique prime over q

All \(L F_n(\zeta_{q^j})\) are \(q\)-units with residue
\(L/n\bmod q\) at their unique prime over \(q\): only the
last denominator \(n=q^{2h}\) attains the maximal
\(q\)-valuation; each twist has residue 1. Each relative
conjugate shares this residue, so
\(T\bmod\mathfrak q=(L/n)^{(n-1)/2}\) is a nonzero **square**
in \(\mathbb F_q\). Hence \(q\nmid g\). Also \(2\nmid g\).

Suppose the discriminant is square, so \(T=\epsilon g U^2\).
At \(\mathfrak q\), the square unit condition and \(q\equiv3\bmod4\)
give \(\epsilon=(\frac gq)\). At 2, reduction gives \(U^2=1\)
in \(\mathcal O_E/2\), which is reduced since the field
discriminant is odd. Thus \(U\equiv1\bmod2\), \(U^2\equiv1\bmod4\),
and \(\epsilon g\equiv3\bmod4\). Quadratic reciprocity now gives
\[
 \boxed{\qquad
 \left(\frac qg\right)
  =\left(\frac gq\right)\left(\frac{-1}{g}\right)
  =\epsilon\left(\frac{-1}{g}\right)=-1 .
 \qquad}
\]
This is a Jacobi symbol for positive odd \(g\) prime to \(q\), set
to 1 when \(g=1\). In particular **primitive actual content
\(g=1\) proves nonsquareness for the entire \(q\equiv3\bmod4\)
prime-power Q3 regime**, as does any \(g\) with symbol \(+1\).
For \(q\equiv23\bmod24\), 2 splits, an odd square is 1 modulo 8
in each factor, and \(T\equiv3\bmod8\); hence independently
\((\frac2g)=-1\). For \(q\equiv7\bmod24\) the same argument
gives \((\frac2g)=+1\).

Equivalently a square hypothesis demands some \(p\mid g\) to
odd exponent with \((\frac qp)=-1\). If \(p\equiv3\bmod4\),
it splits in \(E\), and the two actual place valuations have
odd minimum and equal parity, so **both are odd**. If
\(p\equiv1\bmod4\), it is inert in \(E\), with odd valuation
at its unique place and even rational norm valuation. These
are two different possible sources of content. Neither type
can be dismissed without arithmetic of the actual harmonic
values; in particular an inert source cannot be treated as
an odd rational valuation.

The character restriction alone is sharp at the level of
synthetic norm factors. Choose a prime \(p\equiv1\bmod n\)
and \(p\equiv T\bmod8\) for the indicated rational dyadic
digit (3 or 7), by Dirichlet. Replace just the conductor
\(q\) input by the rational scalar \(p\), and every other
input by 1. The resulting \(T_{\mathrm{syn}}=p^{(q-1)/2}\)
has the same dyadic digit and is a square-residue unit at
\(q\). Its entire odd content lies at one fully split above-
degree prime, which can be arbitrarily large, its primitive
part is 1, and its rational norm is square. This does not
model the exact harmonic values. It shows why the actual
character of the content, rather than residue restrictions
on eligible primes alone, still needs control.

## Composite degrees: a ramification-normalized block test

Let \(n\) now be **any** odd square in Q3, and let \(q\equiv3\bmod4\)
be prime with \(q^{2h}\mid n\), \(h\ge1\). Define \(T\) by the
same stack \(q,q^2,\ldots,q^{2h}\), using the actual \(F_n\)
at this possibly composite \(n\). Its norm is exactly the
corresponding rational subproduct, not necessarily the whole
discriminant squareclass. Every calculation modulo 8 above
still applies: it only uses the dyadic bands of \(F_n\), the
conductor and the even number of \(q\)-layers. In particular
\(T\equiv3\bmod4\).

For the general ramified case let \(k=v_q(g)\),
\(T_*=T/q^k,\ g_*=g/q^k\), and
\(\eta=(\frac{T_*\bmod\mathfrak q}{q})\), allowing \(\eta=0\).
If \(\eta=0\), the valuation of \(T_*\) at \(\mathfrak q\)
is exactly 1: it is divisible by \(\mathfrak q\), but not by
\(\mathfrak q^2=(q)\) by the definition of \(k\).
Thus the rational norm of the block is nonsquare (valuation
\(2k+1\)). Otherwise under a square block hypothesis
\(T_*=\epsilon g_* U^2\). The two reductions now give
\(\epsilon=\eta(\frac{g_*}{q})\) and
\(\epsilon(\frac{-1}{g_*})=(-1)^{k+1}\), respectively, since
\(T_*\equiv(-1)^k3\bmod4\). Hence the necessary condition is
\[
             \left(\frac{q}{g_*}\right)=\eta(-1)^{k+1}.
\]
This also applies when the leading \(q\)-band harmonic
sum vanishes. If \(Q=q^{\lfloor\log_q n\rfloor}\) and
\(H_{\lfloor n/Q\rfloor}\not\equiv0\bmod q\), all values
are units with residue \((L/Q)H_{\lfloor n/Q\rfloor}\) at
their ramified primes, because \(q^j\mid Q\). Their combined
relative degree \((q^{2h}-1)/2\) is even. Thus \(k=0,\eta=1\)
and the original negative sign condition holds.

For the actual \(q=3\) two-layer block \(R_3 R_9\) this is
checked independently by a degree-eight resultant at
\(n=441\) and \(13689=117^2\). At \(441\) the content is
1. At \(13689\) it is \(891=3^4\cdot11\), with \(k=4\)
and \(\eta=+1\), so the necessary sign is negative but
\((3/11)=+1\). Both blocks are nonsquare. In a hypothetical
square full discriminant there must be an odd-valuation
prime of this block that is also odd in the complement.
A block at \(q\) is rationally odd at an unramified prime
only if its order modulo \(q\) is odd, which constrains that
overlap. We do not infer the nonsquareness of the full
discriminant from a nonsquare block alone.

## Exact replay and first remaining obligation

The included python-flint 0.9.0 / SymPy 1.14.0 replay recomputes
the digits from the original coefficients for \(n=3^8\) and
\(q^2,\ q=7,59,79,83,163,167\), via exact modular
cyclotomic orbit products. It independently compares the
actual \(n=49\) relative norm to the integer resultant:
\(g=1\), coefficient bit sizes 1711/1712 and norm bit size 3425.
This is a check of the mechanism, not a newly resolved degree.
For a signed support check the script also exhausts all
\(p\le n/2\) with \((q/p)=-1\) in ten Q3 examples, including
\(n=3^8\) and \(q=167,239\) (the split-2 negative-\((2/g)\)
regime). For \(n/2<p\le n,\ p\ne q\), the first band is a
monomial and cannot contribute. In the lower band the first
reduction uses \(\sum_{j=1}^{\lfloor n/p^\alpha\rfloor}Y^{j-1}/j\)
at \(Y=X^{p^\alpha}\), \(\alpha=\lfloor\log_p n\rfloor\),
and a gcd with \(Y^n-1\). Nonidentity factors lift uniquely
to \(n\)-th roots in their unramified algebras, allowing exact
valuation and quadratic-label recovery. A degree-\(f\)
factor contributes with relative residue degree \(f/2\)
in the inert case, \(f\) in the split case. For the split
case the common content is the minimum over both labels.
The four nonempty marked rows \(p=487,827,167,479\) each
have just one split label of depth one and hence give a
rational odd valuation, not a content contribution. No
marked below-degree prime contributes odd content in
these ten examples. Any marked prime that the hypothetical
square condition requires in these examples must therefore
be above degree. This does not bound or locate those primes
uniformly.

The script accepts an optional prime \(q\) to run the more
expensive exact integral \(q^2\) computation.

Commands: `python3 Yamamura/Research/check_imaginary_quadratic_content.py`,
`python3 scripts/verify.py`. Lean checks the norm-form
identity and modular algebra, not genus theory, relative
cyclotomic norms or the Jacobi-symbol conclusion.

Optional full integer replays completed at \(n=3^8\) and
\(n=59^2\), each in about 40–44 seconds in this environment
with the sparse tower implementation. Both have **actual
content 1**. The respective rational norm bit lengths are
62019260 and 17409163. For each norm, the checker additionally
compares three independent direct modular resultants at
1000000007, 1000000009 and 2147483647. This verifies that
neither case has any paired or inert content, even at
unexamined large primes; the already-known individual
rational witnesses are not claimed as new degree results.

### Last-product projection (optional larger exact replay)

For the order-\(q\) step at \(d=q^j,\ j\ge2\), put
\(Y=X^q\). The minimal polynomial is \(\Phi_d(X)=\Phi_{d/q}(Y)\);
over the smaller coefficient field write each factor as
\(\sum_{r=0}^{q-1}X^r B_r(Y)\). Split the \(q\) conjugates as
\(B\) on one side and \(C\) on the other (multiply the extra
conjugate into \(C\) first). The full product is invariant
and hence belongs to \(X^0\). Its exact coefficient is just
\[
 B_0 C_0+Y\sum_{r=1}^{q-1}B_r C_{q-r}
      \pmod{\Phi_{d/q}(Y)} .
\]
It is unnecessary to expand the large final product in
the top field. For a large degree the shorter unprojected
multiplication is streamed in blocks modulo \(X^d-1\) and
then reduced modulo \(\Phi_d\). Small controls check direct,
projected, and forced-streaming products independently.
With the projected multiplication an isolated exact run
for \(n=79^2\) completed in about 203 seconds; it gave
actual \(g=1\) and norm bit length 56144642. The batched,
low-memory replay then independently reproduced these integers
in about 427 seconds and passed all three direct modular
resultant comparisons (1000000007, 1000000009, 2147483647).
This is a test
of the global content criterion on an actual height where
the earlier full final convolution was killed, not a new
degree frontier.

The first remaining obligation is to show that the **actual**
content has Jacobi sign \(+1\), or to rule out \(T/g=\pm U^2\)
even for contents of sign \(-1\). This requirement is global:
it controls the common content across both labels and the
inert contributions together. Composite degrees require new
work because the omitted conductor factors would no longer
all contain the same quadratic field.

## Lean verification status

`Yamamura.Research.ImaginaryQuadraticContent` compiles under Lean 4.36 and is kernel-checked: the exceptional conductor-3/9 dyadic layer collapse `(3+4z)(1−4z) = 3` in `ZMod 8`, doubled Gauss digits `4(2w−1) = 4`, the integral norm form `(2a+b)²+qb² = 4(a²+ab)+(q+1)b²` — the content-sign algebra, and square-one-mod-four. Registered as graph node `imaginary-quadratic-content-input`. Genus theory and cyclotomic bridges remain unformalized.
