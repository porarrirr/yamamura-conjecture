# An adaptive local detector in polylogarithmic odd-root windows

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7588586666)),
#202, #61, #573, #579 and #580. Mathematical exploration; no fixed
target, result, route, or proof-graph change.

## Statement

Let \(W(T)=(\log T/\log\log T)^{11}\), with natural logarithms.
For every sufficiently large \(T\) and every \(H\le T/20\), one
prime \(p=(1+o(1)) W(T)\), depending on \(T\) but not on \(H\),
is a genuine unit-nonsquare detector at \(n=s^2\) for at least
\[
 \frac12-O\left(
      \frac{W(T)}{H}+
      W(T)^{-5/22}\sqrt{\log W(T)}\right)
\]
of the odd roots \(s\in[T,T+H]\), when \(H\ge W(T)\). Consequently
every such window of length \(8W(T)\) contains composite odd roots
with nonsquare rational discriminant. For \(H/W(T)\to\infty\),
the lower bound is \(1/2-o(1)\), uniformly for these windows.
The same conclusions, with constants depending on the fixed
positive odd integer \(a\), hold at \(n=a^2s^2\).

For a strict-Q3 interval of odd-square roots, apply the statement
to windows fully inside it. Every sufficiently large such block
therefore has gaps at most \(O(W(T))\) in the **root** variable
between certified composite-root cases, including near its
endpoints. In particular an arbitrary square in the block is
within that distance of a certified composite-root square
in the same block. This is a much shorter window than the positive
power of \(T\) in #61 and #580, but only a lower fraction of *all
odd roots*. It proves no prime-root proportion in polylogarithmic
windows, no lower size bound on an odd-valuation prime, and
does not certify the starting degree itself.

## Why precisely these rational primes

The external input is [Matomäki, *Prime numbers of the form
p=m²+n²+1 in short intervals*, Theorem 1](https://www.impan.pl/shop/en/publication/transaction/download/product/82095):
for each sufficiently large real \(Y\) the interval
\((Y,Y+Y^{10/11}]\) contains \(\gg Y^{10/11}/(\log Y)^{3/2}\)
primes \(p\) with \(p-1=u^2+v^2\) and \(\gcd(u,v)=1\).
In contrast to using safe primes, the existence and uniformity of
this pool are unconditional.

For \(p>2\) the primitive representation has \(u,v\) both odd, so
\(p\equiv3\pmod8\). Every odd prime dividing \(p-1\) is \(1\bmod4\):
the primitive representation supplies a square root of \(-1\)
modulo that prime by taking \(u/v\). Set \(x=-2\bmod p\). Then
\((x/p)=+1\) and the order \(M=\operatorname{ord}_p(x)>1\)
divides \((p-1)/2\), an odd number whose prime divisors are all
\(1\bmod4\). In particular there is a unit \(c\bmod M\) with
\(c^2=-1\bmod M\). For each prime divisor the square root lifts to
all its powers since the derivative \(2c\) is invertible, and CRT
combines the lifts. More explicitly, if \(c^2+1=mk\) then at the
next \(\ell\)-power (with \(\ell\mid m\)) take \(c+tm\) with
\(k+2ct\equiv0\bmod\ell\).

We can insist that \(M\gg Y^{5/11}/\log Y\). If
\(M\le B=\lfloor Y^{5/11}/\log Y\rfloor\), then \(p\) divides
\(\prod_{j=1}^B |(-2)^j-1|\), whose logarithm is \(O(B^2)\).
At most \(O(B^2/\log Y)=O(Y^{10/11}/(\log Y)^3)\) distinct
primes exceeding \(Y\) can divide it. This is smaller than the
number supplied by Matomäki. No distribution theorem for the
order of \(-2\) at individual primes is assumed.

## Aligning the detector in every moving window

Put
\[
 e=\left\lfloor\frac{\log(T^2/2)}{\log W(T)}\right\rfloor,\quad
 U=(T^2/2)^{1/e},\quad Y=(4/5)^{1/e}U .
\]
As \(T\to\infty\), \(e\sim (2/11)\log T/\log\log T\).
Rounding changes \(\log U\) from \(\log W(T)\) by
\(O((\log W(T))^2/\log T)=o(1)\), so \(Y\sim U\sim W(T)\).
The available interval \((Y,U]\) is wider than the required
Matomäki interval, since
\[
 \frac{U-Y}{U^{10/11}}\longrightarrow
       \frac{11}{2}\log(5/4)>1.
\]
For the strict constant, \(\log(5/4)\ge 1/5\) by integrating
\(1/t\) over \([1,5/4]\). This is where the exponent 11 and the
\(\log\log T\) denominator come from; no unsupported short-window
asymptotic is invoked for root primes. Pick a prime from
\((Y,Y+Y^{10/11}]\) with the order bound above. For all roots
in the window,
\[
 (2/5)T^2<p^e\le(1/2)T^2,\qquad
 T\le s\le(21/20)T \quad\Longrightarrow\quad
 2p^e\le s^2<3p^e.
\]
Hence the actual leading band is 2 for the same prime throughout
the entire window. The whole construction takes place at a
prime size growing with \(T\), so it does not conflict with
#573's fixed-bank obstruction.

## Exact sign pairing on all roots, and actual discriminant

For odd \(n=s^2\), let \(S_n=1+Z+\cdots+Z^{n-1}\).
The discriminant is \(n\operatorname{Res}(S_n,F_n)\).
This is the derivative formula, with positive sign for \(n\equiv1\bmod4\).
At an unramified root parameter \(p\nmid s\), normalize by \(p^e\).
The factor relating the normalized resultant to the discriminant
is a rational square (\(n=s^2\) and \(n-1\) is even).
The reduction of \(p^e F_n\) in Band 2 is
\(Z^{p^e}+(Z^{p^e})^2/2\). On the nonidentity \(n\)-th roots,
Frobenius permutes the roots and their product is one.
Thus the resultant reduces, up to a nonzero square factor, to
\[
 g(s)=S_{s^2}(x)=\frac{x^{s^2}-1}{x-1},\qquad x=-2\bmod p .
\]
Nonzero negative Legendre character of \(g(s)\) is a unit
nonsquare in \(\mathbb Q_p\) for the normalized discriminant and
proves rational nonsquareness. A zero is discarded, not counted
as either sign. The argument uses the whole resultant, not an
individual norm whose valuation might cancel.

The map \(s\mapsto cs\bmod M\) reverses every nonzero sign because
it sends \(z=x^{s^2}\) to \(z^{-1}\), and
\((z^{-1}-1)/(x-1)=-z^{-1}(z-1)/(x-1)\).
Here \((z/p)=1\) and \((-1/p)=-1\). This map also preserves the
zeros and permutes **all** residue classes, not just units.
A class is zero precisely when \(M\mid s^2\), equivalently when
\[
 D=\prod_{\ell^j\parallel M}\ell^{\lceil j/2\rceil}\ \mid s .
\]
Since \(D\ge\sqrt M\), the exact fraction of negative classes
is \((1-1/D)/2\). This is the reason no lower bound for a
totient ratio is required. In the fixed pattern \(a^2s^2\) one
uses \(z=x^{a^2s^2}\) and the same permutation; the zero period
becomes \(D/\gcd(D,a)\), and the order bound still makes its
density small. Aligning uses \(aT\) in place of \(T\).

Consecutive odd roots step by 2, a unit modulo odd \(M\).
Over the window full periods give the fraction above, with error
\(O(M/H)\) due to the incomplete period. Removing roots divisible
by \(p\) costs \(O(1/p+1/H)\); it is unnecessary to enlarge the
period to \(pM\). Using \(M\le(p-1)/2\) and the lower bound on
\(M\) proves the displayed statement. For the explicit window
length \(8W(T)\), the incomplete-period loss is at most one
period, \(M\le(1+o(1))W(T)/2\), so the lower fraction is at least
\(1/3\) for all large \(T\). The prime roots in this interval have
count \(O(H/\log H)=o(H)\) by interval Brun–Titchmarsh with
modulus one ([Montgomery–Vaughan, The large sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)),
so there are composite odd roots among the successes.
For divergence of \(H/W(T)\) the same removal costs \(o(1)\).

In a Q3 block the root interval
\((\sqrt{3/2}\,2^{k/2},\sqrt{7/4}\,2^{k/2})\) has length
\(\asymp T\). Around any root, a window of the stated length
fits on at least one side after a bounded endpoint adjustment.
Because \(W\) varies by \(1+o(1)\) on this scale, the gap claim
follows. A deterministic search performs only polylogarithmically
many root and prime checks, with integer powering to test the band,
trial factoring of the small \(p-1\) to check the primitive
condition, and direct modular exponentiation for the sign. This
is an asymptotic polynomial-in-\(\log T\) bound, not a practical
claim about the (unknown here) threshold.

## Many distinct local detectors without a coprimality assumption

The prime theorem supplies not just one prime but a pool of size
\[
 m\gg \frac{W(T)^{10/11}}{(\log W(T))^{3/2}}
\]
of primes in the aligned detector interval, each with the stated
large-order lower bound after discarding the small-order exceptions.
Every estimate of the single-detector sign fraction is uniform
over that pool. For \(8W(T)\le H\le T/20\), at least \(2/5\)
of the odd roots in the window are certified by each detector,
for all large \(T\): the lower bound from full periods is
\(7/16-o(1)\). Let \(N(s)\) count distinct certifying detector
primes. Averaging **linearly** gives
\(\operatorname{mean}_s N(s)\ge 2m/5\), with no assumption on
their periods or correlations. If a fraction \(f\) has
\(N(s)\ge m/5\), then the mean is at most \(m/5+(4m/5)f\).
Hence \(f\ge1/4\). The same argument applies for fixed odd \(a\).
After removing the \(o(H)\) prime roots, at least one fifth of
the odd composite roots in each such window have
\(\gg W(T)^{10/11}/(\log W(T))^{3/2}\) distinct local unit-nonsquare
detectors. These are distinct **local places**, not necessarily
distinct primes of odd valuation in the rational discriminant.
The earlier coprimality hurdle concerns increasing the covered
fraction toward one, not forcing many local places on a positive
fraction of roots.

## Reproduction and proof limits

The Lean module verifies the Gaussian residue implication, the
algebraic prime-power lift, inverse argument and sign reversal,
the exact finite pairing count, the zero period and its size, the
Band-2 factorization and band margin, the finite many-detector
first-moment bound, and the scale exponent. Lifting and CRT assembly, the analytic prime theorem
and order count, and the normalized-resultant transfer are the
mathematics above, not a Lean endpoint. The standard-library
Python replay independently checks finite signs, zeros, interval
counts and full small resultants. It does not estimate the
analytic threshold. Neither these controls nor the window
theorem force a witness at every individual root.

Run python3 Yamamura/Research/check_polylog_root_windows.py, then
lake env lean Yamamura/Research/PolylogRootWindows.lean and the
standard project tests and verifier. On Lean/Mathlib 4.36.0, all eight
tests, 4,232 ordinary verification jobs, both research/Target kernel
replays and the axiom/import audit passed (11 direct, 3,696 transitive
research imports). On Python 3.12.16, replay checked 55 Gaussian
primes, 216,268 inverse signs (5,604 negative nonunit classes),
four nontrivial prime-power lifts, 186 moving windows (20 strict Q3),
and 33 actual finite-field resultants (14 negative, two zero, 17
positive) plus 28 simultaneous-detector window checks in 0.89 s,
peak 9,984 KiB.

A precise next hurdle: sign pairing for one detector is exact
but need not stay within a residue already fixed modulo a common
factor of two detector periods. For a shared odd divisor d,
the multiplier c with c² = -1 mod d has c-1 invertible modulo d;
the map fixes only the zero class there. To amplify the
polylogarithmic-window fraction, find multiple adaptive detectors
with disjoint periods (or prove genuine conditional sign balance).
No such selection or balance is assumed here.

## Lean verification status

`Yamamura.Research.PolylogRootWindows` compiles under Lean 4.36 and is kernel-checked: the Gaussian residue implication, prime-power lift identity, geometric sign inversion pairing including nonunit root classes, exact finite split, and the many-detector first-moment bound. Registered as graph node `polylog-root-windows-input`. The analytic assembly and pointwise selection remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PolylogRootWindows` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,232 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).
