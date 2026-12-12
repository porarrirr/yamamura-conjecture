# Phase-free local erasure of fresh prime-power conductor packets

[Scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7649642628).
Related #306, #656, #741, #744, #754, #758. This is a local
squareclass reduction at prescribed degrees; it is not a
uniform selector or a final proof of Yamamura.

Let \(m,q\) be coprime odd positive integers, \(q>1\),
\(n=m q^k\) and \(A=L_nF_n\). Primality of \(q\) is not
needed for the local formula. For \(1\le i\le k\) put
\[
 B_i(X)=\frac{X^{mq^i}-1}{X^{mq^{i-1}}-1}
       =\sum_{j=0}^{q-1}X^{j m q^{i-1}},\qquad
 W_i=\operatorname{Res}(B_i,A).
\]
This is the actual new conductor packet, not a synthetic
signature. The proof uses only the two orders in the quotient,
so for composite \(q\) it groups all conductors that enter at
that step. Denote its even degree by \(d_i\).

## 1. Exact odd-prime signs at any leading digit

Take any odd prime \(p\le n\), let \(P=p^a\) be its
largest power \(\le n\), let \(b=\lfloor n/P\rfloor\),
and set \(u=L_n/P\), which is a \(p\)-unit.
Let
\[
   D_{p,b}=p\,\operatorname{lcm}_{1\le j\le b-1}(p^j-1)
\]
(the empty lcm is 1). If \(q\equiv\epsilon\bmod D_{p,b}\)
with \(\epsilon=+1\) or \(-1\), then every \(W_i\) is a
\(p\)-unit and actually
\[
  W_i \equiv (u/b)^{d_i}
   \begin{cases}
       1 & (\epsilon=+1),\\
       b^{-m q^{i-1}} & (\epsilon=-1)
   \end{cases} \pmod p .
\]
No assumption \(p\nmid m\) or \(p\nmid n\) is needed:
these are polynomial resultants in characteristic \(p\),
with multiplicities retained. Consequently every new
packet is locally square in the plus case; each has
character \((b/p)\) in the minus case. Thus for *even \(k\)*
the full new product is locally square for **either**
choice of sign, although the individual packets can be
nonsquare in the minus case.

Proof. Modulo \(p\), \(A=u\,H_b(X)^P\), where
\(H_b(X)=\sum_{j=1}^b X^j/j\). The constant vanishes and
exactly the denominators divisible by \(P\) survive. The
Frobenius power acts trivially on the resultant residue.
Use reciprocity for \(B_i,H_b\) (the former has even degree)
and evaluate \(B_i\) at every root of \(H_b\), including
multiplicity, with leading factor \(b^{-d_i}\).
The root 0 contributes 1; every other root \(\rho\) has
order dividing \(p^j-1\) for some \(j\le b-1\).
Set \(Y=\rho^{m q^{i-1}}\). If \(Y=1\) the sum is \(q\),
which is \(\epsilon\) in the field. At \(Y\ne1\), the
geometric sum is 1 for the plus choice and \(-Y^{-1}\)
for the minus choice. The same expressions hold at \(Y=1\).
The product of the nonzero roots of \(H_b\) is
\((-1)^{b-1}b\); since \(m q^{i-1}\) is odd, the signs
cancel in the latter case, giving the displayed formula.
In particular none of these roots causes a new contact.

A phase-free sufficient modulus for a known \(p\)
is \(p\,\operatorname{lcm}_{1\le j\le p-2}(p^j-1)\), since
\(b<p\). Taking the lcm over a finite odd prime pool makes
all fresh packets locally square at every prime in that
pool simply by taking \(q\equiv1\) modulo it and \(n\)
above the pool. No real logarithmic Band synchronization is
needed for this *fresh-packet* assertion. The old stationary
values may still vary with \(n\); the statement is a
separation of them, not that the entire local discriminant
is constant on the progression.

## 2. Dyadic phase-free erasure and higher precision

Fix \(h\ge3\), assume \(2^a\le n<2^{a+1}\) with \(a\ge h\),
and put \(U=2^{a-h+1}\), \(K=2^{h-1}\).
Modulo \(2^h\), only terms with exponents divisible by \(U\)
survive in \(2^a F_n\); the constant is zero. Set \(Y=X^U\).
The surviving polynomial \(H(Y)\) has terms from 1 through
\(t=\lfloor n/U\rfloor\), coefficient \(2^{h-1}/j\)
interpreted locally. Here \(K\le t<2K\).
The coefficient at \(Y^K\) is one and the others are even,
so \(H=Y^K(1+2V(Y))\) for an integral Laurent polynomial
\(V\) with exponents in \([-(K-1),K-1]\).
For every odd divisor \(D\) of \(n\) the substitution
\(X\mapsto X^U\) permutes the \(D\)-th roots of unity; the
norm of \(Y^K\) is 1. Write \(E_D\) for the normalized
full \(D\)-th-root product modulo \(2^h\).

If \(D,E>(h-1)(K-1)\) are odd, then
\[
             E_D^{\,E} = E_E^{\,D} \pmod {2^h}.
\]
To prove this without dividing in a dyadic residue ring,
introduce \(Z_D(T)=\prod_{\zeta^D=1}(1+TV(\zeta))\in\mathbb Z[T]\).
For \(j<h\), the trace of \(V^j\) on \(D\)-th roots is
\(D\) times its constant Laurent coefficient: all other
exponents have absolute value strictly less than \(D\).
In \(\mathbb Q[[T]]\), the truncated logarithms therefore
give \(Z_D(T)^E=Z_E(T)^D\bmod T^h\).
Both series are actually integer polynomials, so substitution
\(T=2\) is legitimate modulo \(2^h\). This does not use
division in the dyadic unit group. If \(m>(h-1)(K-1)\),
odd powering by \(m\) is an automorphism of that group;
hence
\[
 E_{m q^i}=E_m^{q^i},\qquad
 W_i\equiv (L_n/2^a)^{d_i}\,E_m^{\,q^{i-1}(q-1)}
       \pmod {2^h}.
\]
In particular if \(q\equiv1\bmod2^{h-2}\), each \(W_i\)
is \(1\bmod2^h\), since odd units have exponent dividing
\(2^{h-2}\). At squareclass precision \(h=3\) this imposes
**no extra congruence on odd \(q\)**, and \(m\ge7\) suffices.
Thus above any old odd-square core \(m>1\), all fresh packets
are dyadic squares without assuming a particular quartile.
The stronger residue \(1\bmod16\) can fail without the
corresponding congruence: the actual first packet for n=441, m=49, q=3 is 9 modulo 16 after the normalized scalar.

For comparison, at \(h=3\) the normalized full-root table is

| \(t\) | \(E_1\) | \(E_3\) | \(E_5\) | \(E_D,\ D\ge7\) odd | full critical unit |
|---|---:|---:|---:|---:|---:|
| 4 | 3 | 5 | 1 | 1 | 3 |
| 5 | 7 | 5 | 1 | 1 | 7 |
| 6 | 5 | 1 | 5 | 5 | 1 |
| 7 | 1 | 5 | 5 | 5 | 5 |

For the last three columns one can use the two trace terms of
\(\prod (1+2V)\) modulo 8. The last column divides the
full-root unit by the root-1 value; the stationary LCM scale
has even exponent. This recovers the usual Q3 squareclass
where \(t=6\). By Möbius inversion the scalar of an individual
odd conductor \(d>1\) modulo 8 is determined by these three small
members \(D=1,3,5\), namely the product of
\((E_D/E_{\rm large})^{\mu(d/D)}\) over these \(D\mid d\).
No assertion about individual quadratic branch units follows
from this scalar result.

## Replay and remaining gap

Run python3 Yamamura/Research/check_phase_free_fresh_packets.py
(Python 3.12, FLINT 0.9, SymPy 1.14). Odd-prime direct leading
resultants and independent small geometric remainders include
ramified cases and a nontrivial third digit. The dyadic table and
144 power-law comparisons use independent integer resultants on
the reduced polynomial. The Lean module checks the geometric
sign identities and the integral two-trace norm identity
modulo 8; the number-field/resultant and higher-precision
generating-series bridges are written proofs.

The local erasure makes it possible to preserve actual collision
configurations while varying remote conductor blocks; it does not
force a noncancelling prime for an arbitrary fixed input. In
particular erasure of the fresh packets and preservation of the
old harmonic digit are distinct obligations.
