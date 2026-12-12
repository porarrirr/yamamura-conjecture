# Mixed square conductors: a full independent block and a marked full sign

[Parent #1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
Extends the pure prime-power auxiliary rank and actual Band-2 transfer
of [#284](https://github.com/porarrirr/yamamura-conjecture/pull/284)
to mixed square conductors. The fact proved for *all square indices*
is about a specific integer seed, not about the full discriminant.
No endpoint, graph, verifier or toolchain change.

## 1. Every odd square-index seed is nonsquare

For odd \(d>1\) put \(E_d=\Phi_d(-2)=\Phi_{2d}(2)\).
If \(d=u^2\), \(u>1\) odd, set \(r=\operatorname{rad}(u)\),
\(t=d/r\), \(x=2^t\), \(P(X)=\Phi_{2r}(X)\), and
\(2m=\deg P=\varphi(r)\). Then \(t\ge r\) and
\[
 E_d=P(x),\qquad P(x)=x^{2m}P(1/x).
\]
The first identity follows from the orders of the roots of
\(\Phi_{2r}(X^t)\); the second is reciprocity. Since \(r\) is odd
and squarefree,
\[
 P(X)=\prod_{b\mid r}(1+X^b)^{\mu(r/b)},\qquad
 P(0)=1,\quad [X]P(X)=\mu(r)\in\{1,-1\}.
\]
Use the analytic square root \(P(X)^{1/2}=\sum_{j\ge0}c_jX^j\)
with \(c_0=1\), defined for \(|X|<1\).

**Exact dyadic denominator.** In \(c_j\) for \(j\ge1\) the term
\(\binom{1/2}{j}([X]P)^j\) has valuation \(s_2(j)-2j\), where
\(s_2(j)\) is the binary digit sum. This follows from the odd
numerator in \(\binom{1/2}{j}\) and
\(v_2(j!)=j-s_2(j)\). Every other term from the binomial series uses
a smaller \(i<j\) and an integer coefficient of \((P-1)^i\); it
has higher valuation since \(2i-s_2(i)\) is strictly increasing.
Thus the denominator of \(c_j\) is exactly \(2^{2j-s_2(j)}\).
For \(j<m\), \(c_jx^{m-j}\) is integral because
\(t(m-j)\ge2j\). Consequently the partial square root through
\(j=m\) is separated from every integer by at least \(2^{-2m}\).

**Odd-divisor majorant for the remaining terms.** For \(z>0\)
the coefficient-wise absolute majorant, evaluated at \(e^{-z}\),
is at most
\[
 \prod_{b\ {\rm odd},\ b\ge1}(1-e^{-bz})^{-1/2}.
\]
Indeed each binomial factor with exponent \(1/2\) or \(-1/2\)
is majorized by \((1-X^b)^{-1/2}\), and we can enlarge the
finite divisor set to all odd \(b\). The log of the product is at
most \(\pi^2/(24z)\): expanding the logarithm, the inner odd sum
at multiplier \(k\) is \(1/(2\sinh(kz))\le1/(2kz)\).
With \(z=1/\sqrt{m+1}\), the tail in \(x^m P(1/x)^{1/2}\) is
bounded by
\[
 \frac{\exp(\pi^2/(24z)+(m+1)z)}{x(1-e^z/x)}
 < 2^{1+(3/\sqrt2)\sqrt{m+1}-t}.
\]
Here \(x\ge8,\ e^z<3,\ \pi^2<10,\ \log 2>56/81\)
(the first two coefficients of the \(\operatorname{arctanh}(1/3)\)
series), so \((1+\pi^2/24)/\log2<459/224<3/\sqrt2\).

If \(r\) is composite, write \(r=qu\) with \(q\) prime and
\(u>1\), coprime. Then
\[
 r-\varphi(r)=u+(q-1)(u-\varphi(u))\ge q+u-1\ge2\sqrt r-1.
\]
We have \(m+1\le r/2\); for \(r\ge17\),
\(t-2m\ge2\sqrt r-1>1+(3/2)\sqrt r\).
For \(r=15\) directly \(m=4,t\ge15\) suffices. Hence the tail is
strictly below \(2^{-2m}\), so \(\sqrt{E_d}\) cannot be an integer.
This argument also works for nonsquare indices with odd squarefree
radical and \(t>2m+1+(3/\sqrt2)\sqrt{m+1}\); the square-index
condition above is a uniform way to meet the budget.

If \(r=q\) is prime, use
\[
 \sqrt{P(x)}=x^m(1+x^{-1})^{-1/2}(1+x^{-q})^{1/2}.
\]
For \(a_j=(-1)^j\binom{2j}{j}/4^j\), terms before \(a_m\)
again give integers. The alternating tail in the first factor
has absolute value at most \(|a_{m+1}|/x<|a_m|/x\);
the second factor changes the positive product by at most
\(x^{m-q}/2\le |a_m|/(2x)\) using \(x\ge4\).
The sum of the errors is less than \(|a_m|\le1/2\),
the distance from the partial root to the nearest integer.
This recovers the prime-power case of #284.

## 2. Private odd coordinates and actual norm rank

For any odd prime \(\ell\mid E_d\), either
\(\operatorname{ord}_\ell(-2)=d\), or it equals \(d/\ell^{v_\ell(d)}\)
and \(\ell\mid d\). The second alternative follows by reducing
\(\Phi_{\ell^j v}\) mod \(\ell\), giving the root set of \(\Phi_v\)
for \(\ell\nmid v\). The latter prime is necessarily the largest
prime divisor of \(d\) because \(v\mid\ell-1\), and it occurs with
valuation exactly one. To see the valuation, expand the cyclotomic
quotient by Möbius inversion: for \(x=-2\),
\[
 \Phi_{v\ell^j}(x)=
 \prod_{b\mid v}\left(\frac{x^{b\ell^j}-1}
                          {x^{b\ell^{j-1}}-1}\right)^{\mu(v/b)} .
\]
Only \(b=v\) has a nonzero valuation, and its quotient has
valuation one by the odd-prime lifting-the-exponent identity.
A primitive divisor has \(\ell\equiv1\bmod 2d\).

Thus an odd square index \(d>1\) has an odd primitive coordinate
if any of the following hold for its largest prime \(\ell\)
(\(v=d/\ell^{v_\ell(d)}\)):
* \(v\ge\ell\) (balanced);
* \(\operatorname{ord}_\ell(-2)\ne v\) (no exceptional prime,
  in particular for the square of a pure prime power \(q>3\));
* \(\ell\equiv3\bmod8\), even if exceptional. Here \(E_d\equiv1\bmod8\)
  because \(t\ge3\); dividing by \(\ell\) gives a nonsquare unit
  mod 8, so some primitive exponent is odd.
* \(r=\operatorname{rad}(d)\) is composite and
  \(\ell\equiv2,3\bmod5\), even if exceptional. In the Möbius
  quotient for \(E_d\) modulo 5, all \(2^b+1\) with \(b\) odd
  are units; their characters are negative exactly for \(b=1\bmod4\).
  Writing \(b=t c,\ c\mid r\), either some prime of \(r\) is
  \(3\bmod4\) and exactly \(2^{\omega(r)-1}\) terms are negative,
  or all primes of \(r\) are \(1\bmod4\) and either none or all
  \(2^{\omega(r)}\) terms are negative. The parity is even in both
  cases. Hence \(E_d\) is a square unit mod 5, but \(E_d/\ell\)
  is nonsquare mod 5.
* \(r\) is composite, \(\ell\nmid 2^t+1\), and
  \(\big(\tfrac{2^t+1}{\ell}\big)=-1\). In fact \(E_d\equiv1\)
  modulo **both** \(2^t+1\) and \(2^t-1\), since
  \(\Phi_{2r}(-1)=\Phi_r(1)=1\) and \(\Phi_{2r}(1)=1\).
  The value at 1 for composite squarefree \(r\) follows by taking
  the cyclotomic product limit at 1 and canceling each prime in
  \(\prod_{b\mid r}b^{\mu(r/b)}\); \(2r\) is also not a prime
  power. In the exceptional mixed case,
  \(\operatorname{ord}_{\ell}(-2)=v\) cannot divide \(t\) as
  \(t\) drops one copy of each prime in \(\operatorname{rad}(v)>1\),
  so \(\ell\nmid 2^t+1\). The quotient \(E_d/\ell\) has Jacobi
  symbol \((\ell/(2^t+1))=(2^t+1\,/\,\ell)\); the reciprocity
  sign is positive since \(2^t+1=1\bmod4\).
  This test needs only one power modulo \(\ell\), not factoring
  the enormous integer \(2^t+1\).

For **any set \(S\) of square indices with such primitive coordinates**,
the \(E_d\) are independent: in a nonempty subset take the largest
\(d\), whose odd primitive prime is larger than every index in the
subset. It cannot appear in a smaller seed either primitively
(the orders differ) or nonprimitively (too large).
In a block of primes in \([P,2P]\), \(P>2\), all products of at
least two squared primes are balanced because a single other prime
already has square \(\ge P^2\ge 2P\). Singletons also qualify.

### Actual Band-2 transfer

For odd square \(n=s^2\), put \(R_d(n)=\operatorname{Res}(\Phi_d,F_n)\),
\(d>1,d\mid n\). At an odd prime \(p\) in Band 2 at depth \(e\),
with \(p\nmid n\), the reduction is
\[
 p^e F_n(X)=X^{p^e}+\tfrac12 X^{2p^e}\pmod p.
\]
Frobenius permutes the primitive roots; their product is one for
odd \(d>1\). Hence the normalized resultant reduces to
\(2^{-\varphi(d)}E_d\). The \(p\)-scaling and the 2-scalar have
even exponent, so the nonzero unit character is \(\chi_p(E_d)\).
The corresponding \(S_n\) resultant for the full discriminant
has character that of \(B_n=(2^n+1)/3\).
In particular:
* For any **fixed** such \(S\), the actual \(R_d(n)\) are independent
  for **all sufficiently large** \(s\) with \(S\mid s^2\) elementwise.
  For each nonempty subset its product of \(E_d\)'s is nonsquare;
  use the prime number theorem in arithmetic progressions for its
  fixed real character in the exponent-one interval
  \((n/3,n/2]\). The finite list of subsets does not grow in this
  unconditional assertion.
* Under RH and real primitive Dirichlet GRH the uniform budget of
  [#283](https://github.com/porarrirr/yamamura-conjecture/pull/283)
  and #284 also applies to these mixed squares:
  \(\sum_{d\in S}\varphi(d)\le c s\),
  \(c<0.1296455207\ldots/\log2\). To see the small height correction,
  the Möbius product gives
  \(\log E_d-\varphi(d)\log2\le 2^{-t}/(1-2^{-2t})\).
  For distinct square \(d=u^2\) we have \(t\ge u\), so summing
  these corrections costs \(O(1)\) uniformly in \(S\).
  Apply the smooth Band-2 bound to each nonempty subset, with
  \(\log\) of its quadratic conductor \(\le \log4+\log\prod E_d\).
  This conditional assertion is **not** used in the infinite
  family below.
* The auxiliary full column \(B_n\) is independent of these square
  columns as well: \(B_n\equiv3\bmod8\), all \(E_d\equiv1\bmod8\).
  That auxiliary independence alone does not guarantee a prime in
  the required actual band; the full conductor can be much larger
  than the low-block analytic budget.

## 3. Unconditional arbitrary mixed rank with a marked full nonsquare

For each fixed integer \(m_0\ge1\), choose \(m_0\) distinct primes
\(q_i\equiv1\bmod9\), different from 19, in a sufficiently large
dyadic interval \([P,2P]\). Such a choice exists by PNT in the
fixed progression \(1\bmod9\). Let \(s_0=\prod_i q_i\), and let
\(S=\{(\prod_{i\in I}q_i)^2:\varnothing\ne I\subseteq[1,m_0]\}\).
The preceding independence applies to the \(2^{m_0}-1\) square
conductors in \(S\).

**Neutrality extends to every conductor involving a seed prime.**
More generally, if \(a=-2\bmod p\) has order \(T\), \(T\nmid d\),
and \(q\mid d\) satisfies \(q\equiv1\bmod T\), then
\(\Phi_d(a)=1\): in the Möbius product, pair exponents
\(b=q^j c\) with \(b=q^{j-1}c\), where \(j=v_q(d)\) and
\(q\nmid c\). The bases agree, are nonzero because \(T\nmid d\),
and the Möbius exponents are opposite. At \(p=19\), \(T=9\).
Hence if \(s\equiv7\bmod18\), for **every** \(d\mid n=s^2\)
involving a seed prime \(q_i\), the unit \(E_d\) is exactly 1
modulo 19. This includes the unsquared and mixed conductors,
not only the square block \(S\).

Choose \(s=s_0 k\) with \(k\) prime, \(k\equiv7\bmod18\),
and \(s\equiv5\bmod19\). Since each \(q_i\equiv1\bmod18\),
we have \(s\equiv7\bmod18\), \(n\equiv13\bmod18\).
The full unit \(B_n\equiv14\bmod19\) is nonsquare. In fact
the only conductors not neutral by the preceding test are
\(k,k^2\); their residues are respectively
\[
 \Phi_k(-2)=\frac{a^7-1}{a-1}=5,\qquad
 \Phi_{k^2}(-2)=\frac{a^4-1}{a^7-1}=18\pmod {19},
 \qquad a=-2\bmod19 .
\]
The former is square, the latter is nonsquare. Thus the entire
full-discriminant witness at this prime is isolated in the
single moving conductor \(k^2\), even after the mixed and unsquared
columns are included.

There are infinitely many such \(s\) in strict Q3 with a prime
cofactor \(k\). The irrational rotation by \(\log_2 19\) returns
with bounded gaps to a phase where the dyadic mantissa of
\(2\cdot19^e\) lies strictly between \(1.55\) and \(1.65\).
Then the entire short window
\([2\cdot19^e, (1.01)\,2\cdot19^e)\) is in strict Q3 and Band 2.
Dividing the corresponding interval of square roots by \(s_0\)
gives an interval for \(k\) of length proportional to its left
endpoint. The CRT requirements on \(k\) are one coprime residue
class modulo \(18\cdot19\), so PNT in this fixed progression gives
a prime \(k\) there once the endpoint is large. For these degrees
the fixed-set PNT argument proves actual rank \(2^{m_0}-1\) for \(S\).
At 19 it follows that either \(R_{k^2}(n)\) or the **full** discriminant,
taken as an additional column, augments the square block to rank
\(2^{m_0}\). This does not assert that both additional columns
increase rank simultaneously in general. The seed depends on
\(m_0\); this neither claims unbounded rank on a fixed seed nor
a witness at every Q3 degree.

## 4. Exact controls and remaining obstruction

The checker supplies exact unit sign masks at actual exponent-one
Band-2 primes. The full-discriminant sign is an extra column,
not inferred from square-block rank. The complete square-divisor
block (excluding 1) of the squarefree root \(85085\) gives
31 square columns plus the full column, rank 32 at
\(n=7239457225\). For the marked \(s=5645881393\), with seed
\(37\cdot73\cdot109\cdot127\), there are 15 square columns plus
the full column, rank 16 at \(n=31875976703823620449\).
The \(p=19,e=15\) mark is separately checked: here
\(s/s_0=151\), and all 240 nontrivial conductors involving a
seed prime are neutral. The sole negative unit is at \(151^2\). A larger squarefree
root \(7402395=3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot29\),
with \(n=54795451736025\), has all 127 square columns plus the full
column, rank 128. Here some square indices use the nonprimitive
exception tests rather than balance alone. The 128 selected primes
have exact Lucas certificates.

Exact exception: \(\ell=135433\) is \(1\bmod8\) and the order
of \(-2\bmod\ell\) is 81. Thus \(\ell\) really is a nonprimitive
factor at \(d=81\ell^2\). The primitive quotient is nonsquare
in this particular case by mod 5 and by the new one-power test:
\(2^t+1\equiv3626\pmod\ell\), a nonsquare. Mod 8 gives no
information about it. See [failure note](../failures/square-atom-primitive-mod8.md).
The general square-index nonsquareness proof does not assert a
primitive odd exponent in *every* unbalanced exceptional case.

Replay
`python3 Yamamura/Research/check_mixed_square_atom_rank.py --limit 101`
and `python3 scripts/verify.py`. The checker uses exact dyadic
truncations, independent finite-field polynomial resultants,
Lucas primality certificates, and parity row elimination.
The Lean file covers the dyadic separation and parity lemmas,
balanced arithmetic, marked criterion, explicit phase/Euler
arithmetic and the exact rank pivots on two panels. The analytic
majorant, cyclotomic order fact, Band-2 linkage, PNT/GRH and
recurrence are written proofs, not a Lean endpoint.

The first unresolved obligation is a pointwise negative full sign
or an odd full valuation at each Q3 degree. The independent square
block only forces crossings into nonsquare conductors under a
hypothetical full square; it does not eliminate those crossings.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.MixedSquareAtomRank` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,204 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.MixedSquareAtomRank` compiles under Lean 4.36 and is kernel-checked: dyadic separation of the exact denominator, radical deficit arithmetic, triangular rank of balanced indices, odd numerator preservation, and the marked Band-2 arithmetic behind the mixed square conductor ranks. Registered as graph node `mixed-square-atom-rank-input`. The analytic majorant and rank-128 conductor arguments remain unformalized.
