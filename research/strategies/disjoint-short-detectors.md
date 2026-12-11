# Disjoint adaptive orders in subpolynomial root windows

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7589360290)),
#61, #573, #580 and #581. Mathematical exploration; no changes to
Target, Result, graph, toolchain or verifier.

## Theorems and their limits

Put \(W(T)=(\log T/\log\log T)^{11}\), as in #581. Fix an integer
\(r\ge1\), a fixed residue class containing odd roots, and any
fixed finite set \(\mathcal S\) of rational primes. For sufficiently
large \(T\) there are \(r\) adaptive Band-2 primes \(p_i\sim W(T)\)
whose periods \(\operatorname{ord}_{p_i}(-2)\) are pairwise coprime.
For moving root windows \([T,T+H]\), \(H\le T/20\) and
\(H/W(T)^r\to\infty\), they certify at least
\[
    1-2^{-r}-o(1)
\]
of the odd roots in the chosen class, including with the denominator
restricted to composite roots. Each certified degree has a prime
**outside \(\mathcal S\)** of genuinely odd rational discriminant
valuation, not merely a nontrivial unit class at one of the detectors.
The same proof works at \(a^2s^2\) with any fixed positive odd \(a\).
For one detector, already a sufficiently large constant times
\(W(T)\) suffices to force at least one such composite root in
every window, with the constant depending on the fixed root step.

In particular, if \(\log H/\log\log T\to\infty\), the exceptional
fraction tends to zero in **every** such moving window fitting in
strict Q3. No effective rate uniform in \(r\), polylogarithmic
prime-root asymptotic, or pointwise claim is made. The polynomial
root windows of #61/#580 may have other conclusions about prime roots;
this result is directed at odd and composite roots in much shorter
windows. It extends #581's fixed positive fraction and individual
multiplicity, not its existence at the shortest length \(8W(T)\).

## 1. A fixed congruence in Matomäki's shifted Gaussian pool

Here we supply the fixed-modulus modification, rather than assume
that an unrestricted short-interval theorem gives it. Use
[Matomäki, *Prime numbers of the form \(p=m^2+n^2+1\) in short
intervals*](https://www.impan.pl/shop/en/publication/transaction/download/product/82095)
with its parameters \(\theta=10/11,\ \alpha=11/4\).
Write \(X\) for the detector interval's left endpoint,
\(y=X^\theta\), and call \(p\) Gaussian if \(p-1=u^2+v^2\) with
\(\gcd(u,v)=1\). Equivalently in this range, \(p\equiv3\bmod8\)
and \((p-1)/2\) has no prime factors \(3\bmod4\).
Let \(Q\) be fixed odd squarefree, \(a_0\bmod Q\) with both
\(a_0\) and \(2a_0+1\) units, and impose
\[
                 (p-1)/2\equiv a_0\bmod Q.
\]
Write \(Q_1,Q_3\) for the factors supported on primes \(1,3\bmod4\)
respectively, and \(f(q)=(1-1/(q-1))^{-1}\) for odd primes,
extended to integers by the product over distinct prime factors.
The two main terms in Matomäki's Propositions 6 and 7 both
acquire the **same** factor \(f(Q_3)/\varphi(Q)\):

* In the half-dimensional lower sieve the underlying prime
  progression changes from one class mod 8 to one mod \(8Q\).
  This divides its prime scale by \(\varphi(Q)\). The primes
  of \(Q_3\) are already absent from \((p-1)/2\), so removal
  from the half-dimensional sieve product multiplies it by
  \(f(Q_3)\). For other primes the local divisor densities
  are unchanged by CRT. The congruence in the short-interval
  Bombieri–Vinogradov bound (the \(l=1\) instance of Matomäki's
  Lemma 3) is now modulo \(8Qd\) instead of \(8d\); \(Q\) is fixed,
  so the level can be decreased by this constant without
  changing \(s=\log(\mathrm{level})/\log z\) in the limit.
* In the upper sieve for the discarded two-\(3\bmod4\)-prime
  tail, write \((p-1)/2=n_0p_1p_2\) with \(n_0\) supported on
  \(1\bmod4\) primes and \(p_i>X^{1/\alpha}\); put \(l=n_0p_2\).
  Then \(l\) is coprime to \(Q\) for contributing terms and
  \(n_0\) is coprime to \(Q_1\). In the notation of the paper,
  equations (8)–(9), the progression \(p_1l\equiv1\bmod4\)
  is refined by \(p_1l\equiv a_0\bmod Q\); both are reduced.
  The prime scale in the linear sieve is divided by
  \(\varphi(Q)\). In its Euler product omit all primes of \(Q\),
  since \(2a_0+1\) is a unit; this multiplies (9) by \(f(Q)\).
  For the short-interval remainder arithmetic in Lemma 3,
  the residue of \(lp_1\) solves the old conditions modulo
  \(4d\) and the fixed condition modulo \(Q\). This is a
  **single reduced residue independent of \(l\)** modulo \(4Qd\);
  omit \(d\)'s sharing factors with \(Q\) and absorb the
  constant \(Q\) in the level. The length condition on the
  \(l\)-sum, and the remainder estimate, are otherwise the same.
* The sum over \(n_0\) in Matomäki's Lemmas 4–5 now excludes
  the primes of \(Q_1\). Each contributes the reciprocal of
  its old Euler factor, which at the main-term pole is
  \(1+f(q)/(q-1)=f(q)\). Thus the term \(f(Q_1)\) from the
  linear sieve cancels **exactly**. To justify this change
  directly from Lemma 4, convolve its multiplicative weight
  with the finite-prime-supported inverse Euler series.
  At a fixed \(q\in Q_1\) the inverse is
  \((1-t)/(1+(f(q)-1)t)\) with \(t=q^{-s}\);
  its coefficients are absolutely summable because \(q\ge5\).
  In the summatory convolution split at \(\sqrt X\);
  the tail is \(O(\sqrt X)\) using the \(O(x)\) bound for the
  original summatory function, and dominated convergence
  applies to the main term below the split. This multiplies
  Lemma 4's constant by \(1/f(Q_1)\). Partial summation in
  Lemma 5 then changes the constant by the same factor, with
  no change to the integral.

All auxiliary moduli introduced here are fixed as the detector
size grows, and each progression/weight can depend on them.
In particular, this is not a short-interval distribution claim
for growing \(Q\). The original strict positive margin between
the lower and upper constants is preserved. Consequently there is
an absolute \(c_0>0\) such that the restricted pool has size at least
\[
 c_0\,\frac{f(Q_3)}{\varphi(Q)}\,\frac{y}{(\log X)^{3/2}}
\]
for sufficiently large \(X\) depending on \(Q\).
This is the only extension of the analytic input needed below.

## 2. A uniform upper bound for one common prime factor

Let \(K\) be a fixed odd squarefree integer for the prescribed
congruence \(p\equiv-1\bmod K\). It can include the odd primes
in \(\mathcal S\) and the odd prime factors of the chosen root
progression modulus. Let \(B\) be a large **fixed** constant
and let \(U\) be the product of primes \(q\le B,\ q\equiv1\bmod4\)
not already in \(K\). Also require \(((p-1)/2,U)=1\).
There are \(\prod_{q\mid U}(q-2)\) allowed classes for
\(a_0=(p-1)/2\bmod U\). Summing Section 1 over these lifts, with
\(a_0=-1\bmod K\), gives a lower count
\[
 N\ \ge\ c_K\, \delta_U\,\frac{y}{(\log X)^{3/2}},
 \qquad \delta_U=\prod_{q\mid U}\frac{q-2}{q-1}.
\]
The constant \(c_K>0\) is independent of \(U\); the threshold
may depend on \(U\). The same bound, with \(c_K\) decreased
by an absolute factor, holds after discarding the small-order
detectors of #581: those are only \(O(y/(\log X)^3)\).

For a prime \(\ell\equiv1\bmod4,\ \ell\nmid KU\) with
\(B<\ell\le(\log X)^4\), let \(N_\ell\) count pool primes
\(p\equiv1\bmod\ell\). We prove, uniformly in this range,
\[
 N_\ell \le C_K\,\delta_U\,\frac{y}{(\ell-1)(\log X)^{3/2}}.
\]
Here again \(C_K\) is independent of \(U\), after increasing
the threshold for the fixed \(U\). Sieve **integers \(p\)**
in each relevant class modulo \(8KU\ell\). For primes \(q\)
not dividing \(8KU\ell\), forbid the class \(0\) and also
\(1\) if \(q\equiv3\bmod4\). Set \(\rho(q)=1\) or \(2\)
accordingly and \(g(q)=\rho(q)/q\). The local remainder for
squarefree \(d\) has absolute size at most
\(\rho(d)=\prod_{q\mid d}\rho(q)\): there are that many
CRT classes within the chosen progression, each counted
to within one. All Gaussian primes in the interval pass
this sieve at \(z=X^{1/100}\).

For clarity, the needed upper-bound sieve estimate follows
from an explicit Selberg square. Let \(h(q)=g(q)/(1-g(q))\)
on the allowed sieve primes, and \(G(z)=\sum_{d\le z}h(d)\)
over squarefree products of those primes. The quadratic
main form for weights supported on this set of \(d\)'s is
\(\sum \lambda_d\lambda_e g([d,e])\).
Expanding \(1/g((d,e))\) gives it as
\[
 \sum_{l\le z}\frac{1}{h(l)}
       \left(\sum_{d:\,l\mid d}\lambda_dg(d)\right)^2 .
\]
Choose the inner sum \(\mu(l)h(l)/G(z)\).
Möbius inversion then gives \(\lambda_1=1\), main value
\(1/G(z)\), and
\[
 |\lambda_d|=
 \frac{h(d)}{g(d)G(z)}
 \sum_{\substack{k\le z/d\\(k,d)=1}}h(k)
 \ \le\ \prod_{q\mid d}(1-g(q))^{-1}\ \le d .
\]
In this formula the sums use the same squarefree support.
Squaring the divisor-weight sum on each integer majorizes
the indicator of surviving the sieve. The error over all
pairs is at most \(O(z^6)\), by
\(|\lambda_d\lambda_e|\le z^2\), \(\rho([d,e])\le z^2\)
and at most \(z^2\) pairs.

For fixed sufficiently small absolute \(\eta>0\), consider
the product distribution on squarefree \(d\) supported on
the available primes \(q\le z^\eta\), assigning each prime
independently with probability \(g(q)\). Then
\(\mathbb E\log d=\sum g(q)\log q\ll\eta\log z\), via the
prime Mertens estimate, so at least half the mass has
\(d\le z\). Since its weights are proportional to \(h(d)\),
\(1/G(z)\le2\prod_{q\le z^\eta}(1-g(q))\) over those primes.
Mertens in the two fixed classes mod 4 gives the full
product \(\asymp(\log z)^{-3/2}\). Omitting the primes of
\(K\) costs a fixed factor; omitting \(U\) and \(\ell\)
costs at most \(\prod_{q\mid U\ell}(1-1/q)^{-1}\),
since these primes are all \(1\bmod4\).
The interval scale in one progression is \(y/(8KU\ell)\).
Summing over \(\prod_{q\mid U}(q-2)\) progressions and
multiplying these factors yields exactly the indicated
\(\delta_U/(\ell-1)\). The \(z^6\) error is negligible
uniformly for \(\ell\le(\log X)^4\), with \(K,U\) fixed.
This proves the upper bound with the asserted constant
dependence; using a prime-only upper bound here would
lose a factor \(\sqrt{\log X}\) and would not suffice.

## 3. Selecting pairwise coprime periods

Make a graph on the pool, with an edge if \((p-1)/2\)
and \((p'-1)/2\) share an odd prime. For \(B<\ell\le(\log X)^4\),
the number of such edges is at most
\(\sum_\ell N_\ell^2/2=O_K(N^2/B)\), by Section 2.
For \(\ell>(\log X)^4\), two distinct primes in the
interval cannot share \(\ell>y\); for the remaining
\(\ell\) the number of unordered pairs in one progression
is at most \((y/\ell)^2\). Summing even over all integers
in this range costs \(O(y^2/(\log X)^4)=o(N^2)\)
after \(U\) is fixed. Thus make the fraction of conflicting
ordered pairs arbitrarily small by taking \(B\) large
in terms of \(K,r\), **before** \(X\to\infty\).
Selecting \(r\) pool elements independently with replacement,
the union bound excludes any coincidence or edge with
probability at most
\(\binom r2 (2E+N)/N^2<1\), where \(E\) is the edge count.
In particular there exist \(r\) distinct elements with
pairwise coprime shifted halves, and hence pairwise coprime
orders of \(-2\). The proof does not require a simultaneous
prime conjecture or root residues in short prime windows.

## 4. CRT in root windows and genuine primes outside the list

Use #581's Band-2 interval for each large \(T\), with
\(X=(4/5)^{1/e}(T^2/2)^{1/e}\sim W(T)\),
\(e=\lfloor\log(T^2/2)/\log W(T)\rfloor\). The detector
interval \((X,X+X^{10/11}]\) fits in the leading band
2 for all \(T\le s\le(21/20)T\). Choose the \(r\) primes
above there, keeping the same lower bound on their orders
from #581. For \(M_i=\operatorname{ord}_{p_i}(-2)\) the
negative sign fraction on all residues is
\((1-1/D_i)/2\), with \(D_i=\operatorname{ceilRoot}(2,M_i)
\ge\sqrt{M_i}\), as proved in #581.
For \(a^2s^2\) it becomes \(D_i/\gcd(D_i,a)\).
The miss fraction modulo the product \(M_*=\prod_i M_i\)
is exactly the product of the miss fractions, by CRT.
Requiring odd parity or a fixed root progression does
not change this full-cycle count: include the odd factors
of its step in \(K\), and use that the orders are odd.
In the actual window the incomplete-cycle cost is
\(O_{K,r}(M_*/H)=O_{K,r}(W(T)^r/H)=o(1)\).
Removing roots divisible by a detector separately costs
\(O_{K,r}(\sum_i 1/p_i+1/H)=o(1)\).
Deleting the \(O(H/\log H)\) prime roots by interval
Brun–Titchmarsh does not alter the composite-root bound.
Take \(r\) fixed first; to get an \(o(1)\) exceptional fraction
choose it after fixing an accuracy, never let the fixed
sieve constants silently vary with \(T\).

Include the odd primes of \(\mathcal S\) in \(K\).
For \(p\equiv-1\bmod K\), \(p\equiv3\bmod8\), quadratic
reciprocity gives \((q/p)=+1\) for each odd \(q\in\mathcal S\):
\((p/q)=(-1/q)\), which cancels the reciprocity sign.
The positive integer
\(J=\operatorname{Res}(S_n,L_nF_n)\) (where \(L_n\) clears
denominators as their least common multiple) differs from
\(\operatorname{disc}(F_n)\) by a positive rational square.
For an odd square \(n\), \(J\) is **odd**: at 2 the
normalized leading reduction has one monomial \(Z^{2^e}\),
and its resultant against \(S_n\) is a unit. Thus 2 cannot
be an odd-valuation prime here, whether or not it is in
\(\mathcal S\). A certifying detector has
\((J/p)=-1\), with \(J\) a unit mod \(p\), by the full
Band-2 reduction from #581. Factoring this positive integer,
some odd-valuation \(q\) has \((q/p)=-1\); it cannot be in
\(\mathcal S\). The argument makes no assertion of
distinctness of these \(q\)'s when several detectors succeed.
As the finite list is arbitrary, arbitrarily large fixed
cutoffs are exceeded in density in these moving windows,
also on composite roots. Growing finite lists with an
explicit rate, or coverage of any particular starting
degree, require genuinely new bounds.

## 5. Two genuine packet rows, including arbitrary composite roots

For \(n=s^2\) let
\[
 A_s=\operatorname{Res}(S_s,L_nF_n),\qquad
 B_s=\operatorname{Res}(S_{s^2}/S_s,L_nF_n).
\]
These are integer cyclotomic packets even when \(s\) is composite:
the first contains conductors dividing \(s\), the second those
dividing \(s^2\) but not \(s\), always omitting conductor 1.
They are positive and odd, by conjugate pairs and the same
monomial-at-2 argument. Their product is \(J\).
Both packet degrees as resultant inputs are even, so
changing \(L_n\) to the \(p\)-normalization on either packet
preserves its unit character. For a Gaussian detector with
\(x=-2\bmod p\), \(M=\operatorname{ord}_p(x)\), and \(p\nmid s\),
the two observable signs of \((A_s,J)\) are those of
\[
            \left(S_s(x), S_{s^2}(x)\right).
\]
The full geometric reduction is that of #581, applied also
on the nonidentity \(s\)-th roots for the first sign.
When \(D=\operatorname{ceilRoot}(2,M)\nmid s\),
both residues are nonzero since \(M\mid s\) would imply
\(M\mid s^2\). On every orbit
\[
               s,\quad -s,\quad cs,\quad -cs\bmod M,
               \qquad c^2=-1\bmod M,
\]
the signs give **all four vectors exactly once**.
Indeed negation flips the first sign and leaves the second
unchanged. Multiplication by \(c\) flips the second sign,
and the negation-pair then fills its two first signs.
The orbit has size four away from the zero class:
\(2\), \(c-1\), and \(c+1\) are units modulo the odd \(M\).
This also works for composite shifted halves, unlike
assuming the order or root is prime. Passing from
\((A_s,J)\) to \((A_s,B_s)\) is an invertible binary change
of basis.

For each of the \(r\) disjoint detectors discard the \(1/D_i=o(1)\)
zero fraction and the \(o(1)\) ramified fraction. Over complete
CRT cycles the remaining sign rows are independent and uniform
in \(\mathbb F_2^2\). A uniform \(r\times2\) binary array
has rank two with probability
\[
 (1-2^{-r})(1-2^{1-r})=1-3\cdot2^{-r}+2\cdot4^{-r};
\]
its first column must be nonzero and its second outside
the two-element span. The same incomplete-cycle and fixed
progression estimates as above apply. Consequently for every
fixed \(r\ge2\), at least this fraction minus \(o(1)\) of
the roots in the stated windows have two linearly independent
**actual valuation-parity rows** at distinct primes outside
\(\mathcal S\). To see the implication, form rows
\((v_q(A_s),v_q(B_s))\bmod2\). Each observed detector row
is a binary linear combination of these genuine rows, with
coefficients from the Legendre signs of the primes at that
detector. Forbidden primes have zero coefficients by reciprocity,
and 2 has zero row. A rank-two observed matrix is therefore
impossible if the permitted actual rows span dimension at most one.
In particular at least one of the two primes is odd in the full
discriminant, since the two independent rows cannot both lie in
the kernel of summing their coordinates. **No claim is made
that both are odd in the full discriminant**. For \(r=2\) the
complete-cycle success fraction is \(3/8-o(1)\). The cycle length
is at most \((1+o(1))W(T)^2/4\); choosing a sufficiently large
constant times \(W(T)^2\) for the window still forces a positive
fraction, including a composite root.

For \(a^2s^2\) use the same packets with \(a s\) in place
of \(s\). The exceptional zero classes enlarge by at most
the fixed factor \(a\), and the two transformations
on \(s\bmod M_i\) still apply. This extends the two-tower
idea of #582 to arbitrary composite degree roots and
to these subpolynomial moving windows, with prescribed
finite prime support removed. It does not involve #583's
separate above-degree rank-three witness claim.

## Verification boundaries

The half-dimensional sieve modification, Selberg upper bound,
graph selection, and analytic window assembly are prose
arguments, not Lean endpoints. Lean checks the exact
Euler-factor cancellation, the local Selberg identity, finite
product counts, and the support/odd-valuation escape arithmetic
including the reciprocity law for the excluded primes, the four-sign
pairing, and rank-two extraction from actual rows. The independent
Python replay checks exact rational Selberg identities, actual
Gaussian prime windows, pair conflicts, coprime selection,
CRT sign counts, and the finite-support reciprocity rule.

Run python3 Yamamura/Research/check_disjoint_short_detectors.py,
lake env lean Yamamura/Research/DisjointShortDetectors.lean and the
standard tests and verifier. Lean/Mathlib 4.36.0 passed eight tests,
5,908 verifier jobs, both research/Target kernel replays and the
axiom/import audit (12 direct, 4,664 transitive research imports).
The Python 3.12.16 exact replay passed 36 rational Selberg checks,
519 finite-support reciprocity checks, 33 actual Gaussian-pool and
CRT windows (three full cycles, also for rank two), and 8,093 conflicting
pairs, in 8.09 s (peak 18,300 KiB). Four full normalized-resultant controls
include the strict-Q3 degree 57², where p=1259 rules out an
odd-valuation support confined to primes at most 7. At the
strict-Q3 composite-root degree 159²=25,281, detectors 8819 and 10499
have independent packet signs (−,−) and (+,−), respectively. Both
are congruent to −1 modulo 105; this proves two independent actual
rows beyond 7 at that degree, without locating the row primes.

For the pointwise limit of this method see
[the complete-cycle obstruction](../failures/disjoint-detector-complete-cycle.md).
The next genuinely different obligation is to control a short
incomplete product cycle or give a separate detector for its
specific exceptional degree.

## Lean verification status

`Yamamura.Research.DisjointShortDetectors` compiles under Lean 4.36 and is kernel-checked: exact Euler/Selberg local identities, product counting, reciprocity for forbidden primes, parity-support escape, four-sign coverage, and rank-two extraction. Registered as graph node `disjoint-short-detectors-input`. The analytic sieve modification and full discriminant assembly remain unformalized.
