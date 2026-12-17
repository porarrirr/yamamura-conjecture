# Prescribing individual odd valuations of the full product while avoiding small tests

A mathematical proof candidate for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The roots can be selected. The assertion for every prescribed residual root
remains open. We use the same polynomial for every conductor,
$$
 n=m^2,\quad L_n=\operatorname{lcm}(1,\ldots,n),\quad
 A_n(X)=L_n(1+\sum_{j=1}^n X^j/j),\quad
 R_d=\operatorname{Res}(\Phi_d,A_n),\qquad W=\prod_{1<d\mid n} R_d.
$$
All the $R_d$ are positive: at a nontrivial $n$th root $z$ the integral
$1+\int_0^1(1-t^n)z/(1-tz)\,dt$ equals $A_n(z)/L_n$ and has real part
at least $1-\log 2$; the primitive roots come in conjugate pairs.
The conductor identity on main gives
$\operatorname{disc}(F_n)=m^2 W/L_n^{n-1}$ for odd $m$.

## 1. Result

Write $I=[X,1.01X]$, $L=\log X$. There is an absolute $A$ such that
for every fixed $0<\eta<1/4$, some $c=c(\eta)>0$ works for all
sufficiently large real $X$. Put
$$
 y=c L(\log L)^2/\log\log L,\qquad K=\lfloor c L/\log L\rfloor .
$$
There are $K$ primes $p_i\sim L^A$, **one** exponent $e\ge2$ and one
interval $J\subseteq I$ of length $\gg X/L^A$, common to all patterns.
The primes belong to the second band $2p_i^e\le m^2<3p_i^e$
throughout $J$. The orders $d_i=\operatorname{ord}_{p_i}(-2)>1$
are pairwise coprime, odd, squarefree and have no prime factor $\le L^4$.

Independently choose a symbol in each row from the table below.
For contact rows choose any integers $h_i\ge0$ subject only to
$\sum h_i\le K$. At least $X^{1-\eta}$ different **odd composite**
$m\in J$ realize each pattern, simultaneously with the small-prime
condition below. A unit sign denotes the quadratic character of
the actual $W$ modulo $p_i$.

| Choice | $v_{p_i}(m)$ | $v_{p_i}(W)$ | Condition on $W$ |
| --- | ---: | ---: | --- |
| $+$ | 0 | 0 | square unit |
| $-$ | 0 | 0 | nonsquare unit |
| contact of height $h_i$ | $h_i$ | $p_i^{2h_i}$ | odd valuation |

At a contact the entire list is known:
$$
 v_{p_i}(R_{d_i p_i^j})=\varphi(p_i^j)\quad (0\le j\le 2h_i),\qquad
 v_{p_i}(R_d)=0\quad\text{at all other conductors}.                 \tag{1}
$$
Thus the odd part of that valuation row has **a single one**, even
at a ramified prime. Taking all rows to be contacts gives a $K$ by
$K$ identity minor modulo two. Every nonempty product of the selected
conductors remains nonsquare after including any subset of the other
conductors. In particular $W$ is nonsquare. More generally the first
contact, or any $-$ sign, already proves the symmetric group by the
[odd-square theorem](../../Yamamura/Research/OddSquareGalois.lean).
For $h_i=0$ the prime is a simple factor of $W$. The exponent of the
*rational discriminant* can differ by an even integer.

For every prime $5\le r\le y$ and every $a\ge1$ with
$2r^a\le n<3r^a$, the test value $3(1+2^n)$ is $9\bmod r$.
The same test is **zero** at every contact. Consequently one may
avoid all these small detectors and have $K$ more specified primes
at which the detector fails but the full product has odd valuation.
For $X^2=(8/5)2^k$, the whole construction is strictly in the third
dyadic quarter. The proof also permits a preassigned even modulus
$2\le U\le X^{c}$ with $m\equiv1\bmod U$.

### Comparison

* [#823](https://github.com/porarrirr/yamamura-conjecture/tree/1444e8f7a1f334f9621c7492cf23af0e4f2b997e)
  gives **more** simultaneous simple factors, using smooth shifted
  primes. Here the orders have disjoint large prime factors. This
  permits switching individual contacts to either unit sign while
  keeping the small-prime restrictions, and identifies a diagonal
  odd minor inside each degree.
* [#958 §§2–4](https://github.com/porarrirr/yamamura-conjecture/blob/406d079d6908e03396559239941efed55493c618/research/strategies/moving-band-cutoff.md)
  supplies the small-prime cost and the sieve framework. Its large
  primes have $p\equiv7\bmod8$ and encode two nonzero symbols. Here
  $p\equiv3\bmod8$ enables the zero, and two adjacent digits ensure
  an exact depth. The residue for a contact is noninvertible, so
  this construction does not give prime roots.
* The local argument uses the first-digit case of
  [#937](https://github.com/porarrirr/yamamura-conjecture/pull/937)
  and the unique tame order of
  [#921](https://github.com/porarrirr/yamamura-conjecture/pull/921).
  We give its short proof to make the dependence on ramification clear.

## 2. The second digit and the whole valuation row

Let $p\ge5$, $p\equiv59\bmod120$, $v=(p-1)/2$ and assume
$2p^e\le n<3p^e$, $e\ge2$. Write $a=v_p(n)$,
$c_p=\lfloor n/p^{e-1}\rfloor-2p$, $C=L_n/p^e$ and $d=\operatorname{ord}_p(-2)$.
Since $p\equiv3\bmod8$, $2^v=-1$ and $(-2)^v=1$ in the residue field.
Thus $1<d\mid v$. Reduction gives
$$
 A_n(X)\equiv (C/2)X^{p^e}(2+X^{p^e})\pmod p .
$$
Among roots of unity the sole possible zero reduces to $-2$.
The product over all nontrivial $n$th roots, with multiplicities
retained on reduction, gives
$$
 W\equiv(C/2)^{n-1}(2^n+1)/3 \pmod p .
$$
Indeed their product is one and their monic polynomial is the geometric
sum, evaluated at $-2$ and raised to the power $p^e$ in the residue field.

For $m\equiv1\bmod v$, we have $n\equiv1\bmod 2v$ by oddness.
For $m\equiv2\bmod v$ we have $n\equiv4+v\bmod 2v$.
Thus $3(1+2^n)$ gives respectively $9,-45$. The latter has character
$(-5/p)=-1$ since $p\equiv3\bmod4$ and $p\equiv4\bmod5$.
Finally $m\equiv0\bmod v$ gives $n\equiv v\bmod 2v$ and $d\mid m$.

For the last case assume $e\ge a+1$. In an algebraic closure of
$\mathbb Q_p$, normalized by $v_p(p)=1$, take an $n$th root $z$
reducing to $-2$. Its prime-to-$p$ part is the unique lift of $-2$
of order $d$. The exponent $p^{e-1}$ kills its $p$-part and fixes
this lift $t$. In particular $t^p=t$ and $t\equiv(-2)^p\bmod p^2$.
Only indices divisible by $p^{e-1}$ survive modulo $p^2$, so
$$
 C^{-1} A_n(z)\equiv t+t^2/2+
       p\sum_{\substack{1\le u\le 2p+c_p\\ p\nmid u}}(-2)^u/u
                    \pmod {p^2}.
$$
For $Q_p(b)=(b^{p-1}-1)/p$ the first two terms together give
$2p Q_p(2)\bmod p^2$. The first two complete blocks of the sum
give $(1-2)\sum_{u=1}^{p-1}(-2)^u/u$ modulo $p$; the last block
gives $4\sum_{u=1}^{c_p}(-2)^u/u$. The binomial expansion of
$(1-(-2))^p$ gives
$\sum_{u=1}^{p-1}(-2)^u/u=2Q_p(2)-3Q_p(3)\bmod p$. Therefore
$$
 C^{-1}A_n(z)\equiv p\,D_p(c_p)\pmod{p^2},\qquad
 D_p(j)=3Q_p(3)+4\sum_{u=1}^j(-2)^u/u\pmod p.                     \tag{2}
$$
The digit calculation itself works for any $p\ge5$ with a contact.
For $0\le j<p-1$ the difference $D_p(j+1)-D_p(j)$ is nonzero.
No distributional hypothesis on Fermat quotients is needed.

If $D_p(c_p)\ne0$, every such $z$ contributes depth one. For each
$j=0,\ldots,a$ there are exactly $\varphi(p^j)$ of order $dp^j$,
obtained by multiplying $t$ by primitive $p^j$th roots. Reduction is
injective on prime-to-$p$ roots, so no other factors contribute. This
proves (1), with $a=2h_i$, and its sum is $p^a$.

## 3. Prime selection

Let $\mathcal B$ contain the primes $5\le r\le y$ for which a second
band intersects $[X^2,(1.01X)^2]$. Start with the even modulus
$$
 M=\operatorname{lcm}(U,2,(r-1)_{r\in\mathcal B}).
$$
We use the estimate
$$
             \log M\le\log U+O(y\log\log y/(\log y)^2)=O(cL).       \tag{3}
$$
This is exactly [#958, (1)](https://github.com/porarrirr/yamamura-conjecture/blob/406d079d6908e03396559239941efed55493c618/research/strategies/moving-band-cutoff.md).
Its assumptions are $L^{9/10}\le y\le L^{11/10}$ and the same $I$,
so the exponent in a band may vary with $r$. We use that analytic
argument as a paper input. Without that estimate one may simply take
$y=cL$ and use $\log\operatorname{lcm}(1,\ldots,\lfloor y\rfloor)=O(y)$.
Nothing below needs the structure of $M$ beyond its size and divisibility.

Take a sufficiently large fixed $A$, and put
$$
 e=\left\lfloor \frac{\log(X^2/(5/2))}{A\log L}\right\rfloor,\quad
 P=(X^2/(5/2))^{1/e},\quad H=P^{9/10}.
$$
Then $P\sim L^A$, $eH/P=o(1)$ and, for all $P<p\le P+H$,
$p^e=(1+o(1))X^2/(5/2)$. Thus the whole of $I$ is in one second
band at each of these primes.

We need $\gg H/(\log P)^2$ primes in this interval with
$$
 p\equiv59\bmod120,\qquad v=(p-1)/2,\qquad
 \ell\mid v\ \Longrightarrow\ \ell>L^4\quad(\ell\text{ prime}).     \tag{4}
$$
Here is the sieve argument, including the change of congruence.
The primes $2,3,5$ cannot divide $v$ in this progression. For each
prime $7\le\ell\le L^4$ prohibit $p\equiv1\bmod\ell$.
For each squarefree product $u$ of sieving primes this intersection
and the original progression form one reduced class modulo $120u$.
The main term with prime weight $\log p$ is
$(H/\varphi(120))/\varphi(u)$. Use the absolute sieve exponent
$C_0$ in [#958 §2](https://github.com/porarrirr/yamamura-conjecture/blob/406d079d6908e03396559239941efed55493c618/research/strategies/moving-band-cutoff.md)
with $g(\ell)=1/(\ell-1)\le 2/\ell$.
This is just truncated inclusion-exclusion in the blocks
$z^{2^{-j-1}}<\ell\le z^{2^{-j}}$, $z=L^4$, with even cutoffs
$2(j+B)$ and the preceding odd cutoffs. The sum of local densities
in each block is absolutely bounded by Mertens' estimates.
In the independent main terms the even and odd bounds differ by
at most $C^{2(j+B)}/(2(j+B))!$ and the block survival probabilities
are bounded below. Subtract from the product of all upper bounds
each single upper-minus-lower gap times the other upper bounds.
For fixed large $B$ this retains a positive proportion of the
main product. The moduli have $u\le z^{C_0}$ with
$C_0=\sum_{j\ge0}2(j+B)2^{-j}$; the summed absolute remainder
costs at most $O(1+\log\log z)$ times the sum of individual errors.

Choose $A>100(C_0+1)$. All moduli are below $P^{1/10}$.
By [Perelli–Pintz–Salerno, (2) and theorem on pp. 529–530](https://www.numdam.org/article/ASNSP_1984_4_11_4_529_0.pdf#page=2),
with interval exponent $9/10$ and distribution exponent $1/5<9/10-1/2$,
the summed errors are $O_B(H/(\log P)^B)$ for arbitrarily large
fixed $B$. The extra prime powers cost at most
$O(P^{1/10+1/2}(\log P)^2)$, by summing the trivial bound per
modulus. Since the main sieve product is comparable to $1/\log z$,
removing the logarithmic weights proves (4) with the required count.

Discard any candidate sharing a prime factor of $pv$ with $M$.
There are $O(L)$ prime divisors of $M$ and the cost is
$O(L(1+H/L^4))$. We can also require $v$ squarefree. For repeated
factors $\ell\le P^{2/5}$, sum $1+H/\ell^2$ over
$L^4<\ell\le P^{2/5}$. For $\ell>P^{2/5}$ write $p=1+2b\ell^2$.
There are $O(P^{1/5})$ choices for $b$, each with
$O(1+H/\sqrt{bP})$ possible integers $\ell$. Both losses together
are $O(P^{2/5}+H/L^4+P^{1/5}+HP^{-2/5})=o(H/(\log P)^2)$.

## 4. Selecting a common interval of good digits

At such a prime the continuous function
$$
                         t_p(x)=px^2/p^e-2p
$$
has derivative between $4P/X$ and $7P/X$ on $I$ for large $X$.
Its range lies in $(0,p)$ and contains $\gg P$ entire unit cells.
By (2), at least half of each consecutive pair of cells have a
nonzero digit. Retain the middle half of each good cell. Their
preimage has measure $\gg X$, uniformly in the prime.
Summing over $p$ gives a point $x_0\in I$ good in these middle halves
for $\gg H/(\log P)^2$ of the primes. An interval $J$ of length
$X/(100P)$ starting at $x_0$ in one of the two directions within $I$
keeps every retained digit fixed, since the change is at most $7/100$.

Choose $K$ primes among these with pairwise coprime $v_i$ greedily.
Each $v_i$ has only $O_A(1)$ prime factors by (4); each factor costs
$O(1+H/L^4)$ other choices. Thus there are enough. Also $v_i<P<p_j$
for all $i,j$. Since $d_i\mid v_i$, this gives all the stated order
properties. No assertion of primality of $v_i$ is required.

## 5. Realizing every prescription

Impose $m\equiv1\bmod M$. At each selected prime prescribe
$$
\begin{array}{c|cc}
 &m\bmod v_i &\text{condition at }p_i\\ \hline
 +&1&m\equiv 1\bmod p_i\\
 -&2&m\equiv 1\bmod p_i\\
 \text{contact at }h_i&0&m\equiv p_i^{h_i}\bmod p_i^{h_i+1}.
\end{array}
$$
All moduli are coprime. Moreover $a=2h_i\le 2K< e$ if $c$ is small
enough in terms of $A$. To guarantee compositeness even for a pattern
of units, also prescribe divisibility by a prime $r_0\in(L^3,2L^3)$
not dividing $M$. Such a prime exists by the prime number theorem
and $\omega(M)=O(L)$. It is coprime to every selected modulus.
The total modulus $T$ has
$$
 \log T\le\log M+O(\log L)+(3K)(A+o(1))\log L<(\eta/2)L
$$
by decreasing $c$. The Chinese remainder theorem gives at least
$|J|/T-1>X^{1-\eta}$ odd composite roots for each pattern.
For $r\in\mathcal B$, $m^2\equiv1\bmod(r-1)$ gives the asserted
small-prime value. Equations (1) and (2) finish the proof.

In particular the $4^K$ words with heights restricted to 0 and 1
need only the same $K$ primes. Alternatively fix $K-1$ simple contacts
and let the remaining height vary up to $K$. This allows one prescribed
valuation of $W$ as large as $X^{2Ac+o(1)}$, while a different row
can still give a simple factor. The total height budget keeps the
second digit constant even at the largest ramification.

## 6. Exact finite checks and verification boundary

For a separate finite example let $u=\lfloor\sqrt{(8/5)2^{641}}\rfloor+1$.
Take the following six primes. Here $v_i=d_i$ is itself prime.
The exponent may differ between primes in this finite example.

| $p_i$ | $d_i$ | $e_i$ | digit $c_{p_i}$ | $D_{p_i}(c_{p_i})$ |
| ---: | ---: | ---: | ---: | ---: |
| 5099 | 2549 | 52 | 1897 | 4804 |
| 12659 | 6329 | 47 | 3124 | 10396 |
| 19259 | 9629 | 45 | 5180 | 12262 |
| 30539 | 15269 | 43 | 2082 | 25310 |
| 50459 | 25229 | 41 | 10460 | 27446 |
| 87299 | 43649 | 39 | 80082 | 72000 |

The interval $[u,u+T-1]$ with $T=241443713280\prod v_i p_i^2$
is inside strict Q3. The second-band tests through 1000 are constant on it, at $13,43,61,97,107,197,257,569,683$.
The first factor of $T$ is the lcm of their periods and 2.
The script constructs one root for each of 4096 words, checking the
two expressions for the digit and all congruence conditions. It uses
$m\equiv1\bmod p_i^2$ in the unramified cases. There is no auxiliary
$r_0$ requirement in this finite check. The all-simple word gives

~~~
3820969779249850015169245224154095495313472672496999873723082565434265848689735508823282790044161
~~~

Its first second-band detector is 1031. Thus it is outside the
residual set. The large examples use the local formula, with no
expansion of a determinant of degree $m^2$. Separately, at $m=27$
the script computes all six resultants modulo $19^2$ from the full
coefficient list. Only $R_9$ has positive depth and its residue is
342, of depth one. This tests the first-digit argument at a small
degree without needing the progression in §3.

### A block with all six contacts below the detection cutoff

Use $u=\lfloor\sqrt{(8/5)2^{7329}}\rfloor+1$. Here the cutoff is
100000, **including** the six selected primes. For the other 364
second-band primes up to that cutoff take $M$ the lcm of 2 and
their $r-1$. Put $T=100003\,M\prod v_i p_i^2$.
The bit lengths of $M,T$ are 2307 and 2609. In $[u,u+T-1]$
the same 370 primes up to the cutoff stay in the second band, the
other primes from 5 to the cutoff stay out, and all six second
digits are fixed.

| $p_i$ | $d_i=v_i$ | $e_i$ | digit $c_{p_i}$ | $D_{p_i}(c_{p_i})$ |
| ---: | ---: | ---: | ---: | ---: |
| 64019 | 32009 | 459 | 17671 | 28616 |
| 65579 | 32789 | 458 | 24241 | 56284 |
| 74099 | 37049 | 453 | 50309 | 30830 |
| 81899 | 40949 | 449 | 37642 | 76144 |
| 88379 | 44189 | 446 | 35867 | 48175 |
| 90659 | 45329 | 445 | 49095 | 33440 |

For each word take $m\equiv1\bmod M$, $m\equiv0\bmod100003$ and
use the same four choices as before. The script verifies pairwise
coprimality and produces a unique 3665-bit root in the interval for
each of the 4096 words. In the $2^6$ all-contact words there is no
second-band detector through 100000, **and** each of these six primes
has odd valuation in the full product. In the all-simple word the
first detector is 100517. For the finite blocks we check exact
integer endpoints and residues. The prime-counting estimates in §3
are not used to certify either block.

[PrescribedOddContacts.lean](../../Yamamura/Research/PrescribedOddContacts.lean)
proves that adjacent digits cannot both vanish, sums the given
totient depths over the actual nontrivial divisors and applies the
discriminant and Galois theorems on main. The individual valuation
table, nonzero layers, prime supply, interval selection and CRT
construction are paper arguments. We do not assume that all
unselected primes pass the second-band test.

Run with the repository's Lean 4.36.0, Python 3.12.16 and SymPy 1.14.0.

~~~sh
python3 Yamamura/Research/check_prescribed_odd_contacts.py
lake build Yamamura.Research.PrescribedOddContacts
python3 scripts/verify.py --report .lake/prescribed.json
~~~
