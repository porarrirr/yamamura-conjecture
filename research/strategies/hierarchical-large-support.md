# Geometrically separated Band-2 probes force a growing support cut

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#604](https://github.com/porarrirr/yamamura-conjecture/pull/604),
[#607](https://github.com/porarrirr/yamamura-conjecture/pull/607),
[#608](https://github.com/porarrirr/yamamura-conjecture/pull/608) and
[#610](https://github.com/porarrirr/yamamura-conjecture/pull/610).
This is a growing-cut family theorem, not a density-one assertion
with that growing cut, and not a pointwise theorem for every root.
The analytic input is unconditional and effective, including a
possible exceptional real zero.

## Statements

Let N=2^K. Fix r≥2, γ>7/12 with γ<1, an arbitrary ε>0,
and optionally a fixed odd cofactor a and a fixed reduced progression
for the prime root parameter q. For every sufficiently large strict-Q3
block there is a panel of r primes, all giving leading Band 2
throughout the block, such that:

1. The panel primes make every odd prime ℓ≤c log N a square residue,
   for some c>0 depending on the fixed parameters.
2. Each of the 4^r ordered joint row patterns of the two actual
   cyclotomic packets (the first packet and the whole product) holds
   on a separate reduced progression of q. In every root interval
   (T,T+H] within the block with H≥T^γ, each such progression
   contains ≫ H T^(-ε)/log T primes q with s=aq and n=s².
3. A pattern with a negative full bit forces an actual odd full
   discriminant valuation at a prime >c log N. Two independent
   observed rows force two actual independent valuation-parity
   rows at distinct primes >c log N. The two primes need not
   both be odd in the full product, and their identities are not
   recovered by the detector signs.

For fixed 0<ρ<1 one can instead have r of order log log N
and a cutoff ≫(log N)^ρ, with the same per-pattern count
and the same root-window threshold. This yields genuine many-probe
witnesses even after a growing support cutoff; it is not uniform
coverage of every prime root. It uses neither infinite safe-prime
pairs nor unproved independence of periods.

A product-of-primes version is proved below: for a fixed k and prime
roots in k disjoint comparable boxes with product in strict Q3,
one may force rank k+1 outside c log N on ≫ N^(1/2−ε)/(log N)^k
tuples in each sufficiently large such block. This upgrades the
fixed-cut multivariate statement of #608 on these selected families,
not its exact density assertion.

## Uniform effective arithmetic progressions

We use [Thorner–Zaman, *Refinements to the prime number theorem for
arithmetic progressions*, Theorem 1.1 and (1.7)–(1.8)](https://arxiv.org/pdf/2108.10878).
For fixed γ>32/37, choose a sufficiently small positive η=η(γ).
For the applications choose this exponent slightly smaller than the
window exponent in the theorem, to absorb fixed endpoint ratios.
If h≥x^γ, h≤x, M≤x^η and (u,M)=1, then the number of primes
in (x−h,x] in class u modulo M is
\[
              \gg_\gamma \frac{h}{M^{3/2}\log x}.
\tag{1}
\]
Here and below the threshold is sufficiently large. To check the
hypotheses, take θ at worst 32/37 and use their effective
\(1-\beta_1\gg M^{-1/2}\) and (1.7) (or λ=1 without a zero).
This gives \(\lambda\gg M^{-1/2}\) even in a residue class
biased against primes. Thus \(\lambda h/\varphi(M)\gg
x^{\gamma-3\eta/2}\), with exponent strictly above
\(32/37+\epsilon_0\) for small fixed \(\epsilon_0>0\).
Also the denominator in their relative-error exponent is at
most \(\eta\log x+o(\log x)\), uniformly for \(h\ge x^\gamma\):
the terms with \(\log(x/h)\) and \(\log x\) carry sublinear
powers. Choose η so that the effective implied error constant
times \(\exp(-c_1/(2\eta))\) is smaller than \(1/2\).
Then retain the full λ main term and divide by log x.
No prime-asymptotic with λ silently set to one is used.

## Hierarchical selection with a growing excluded set

Take a fixed sufficiently large integer L (scale ratio) and
a fixed large integer E (top depth). Use
\[
 e_i=E L^{r-i},\qquad P_i=N^{1/e_i}\quad (1\le i\le r).
\]
The ith entire-block Band-2 pocket is
\[
 [\, (3N/5)^{1/e_i},\ (7N/10)^{1/e_i}\,].
\]
Indeed throughout the Q3 interval \(2p_i^{e_i}\le n<3p_i^{e_i}\).
Its right endpoint is comparable with \(P_i\), and its width
is bounded below by a fixed positive constant times \(P_i/e_i\),
by the mean-value theorem for the exponential. For fixed r,
or for \(L^{r-1}\le(\log N)^{1-\rho}\), each width is at least
\(x^\gamma\) for the right endpoint x once N is large:
\(P_1\ge\exp((\log N)^\rho/E)\) and
\(e_i\le E(\log N)^{1-\rho}\). The pockets are disjoint for
large N as \(P_{i+1}=P_i^L\).

Choose \(Y=\lfloor c_0\log P_1\rfloor\), \(c_0>0\) small,
and let K0 be the odd squarefree product of the primes ≤Y,
also including the odd prime factors of the fixed cofactor and
progression moduli. Write \(m_i=(p_i-1)/2\). At stage i impose
\[
  p_i\equiv3\pmod8,\qquad
  p_i\equiv-1\pmod{K_0\prod_{j<i}m_j}.
\tag{2}
\]
These are reduced and compatible. The modulus size is the point
of using separated scales: \(\log K_0\le 2Y+O(1)\) by a prime
Chebyshev bound for sufficiently large Y, while
\[
   \sum_{j<i}\log m_j\le\sum_{j<i}\log P_j
        \le \frac{\log P_i}{L-1}.
\]
Thus \(8K_0\prod_{j<i}m_j\le x^\eta\) throughout the relevant
right endpoints if \(c_0\) is sufficiently small and L sufficiently
large. Apply (1) at each stage without a uniform simultaneous
prime-pair assumption. The shifted halves are odd and pairwise
coprime: if an odd prime divided an earlier m_j and p_i−1
then (2) gives \(p_i-1\equiv-2\) at it, contradiction. They are
coprime to \(K_0\) for the same reason.
There is no need to know the exact order of −2 or for m_i itself
to be prime; \((-2)^{m_i}=1\) follows from \(p_i\equiv3\bmod8\).
Put \(D=\prod_i m_i\). The same geometric sum gives
\[
       D\le P_r^{L/(L-1)}\le N^{2/E}.
\]
If r is fixed then \(Y\gg\log N\); if
\(r=1+\lfloor(1-\rho)\log_L\log N\rfloor\), then
\(Y\gg(\log N)^\rho\). Constants may depend on the fixed
parameters. The prime count (1) is what permits taking the
cutoff modulus as a small **power** of the smallest probe,
rather than merely a power of its logarithm.

## Four exact signs without Gaussian orders

For each odd square n=s² and j=s or n, the normalized resultant
of \(S_j(X)=1+\cdots+X^{j-1}\) with \(F_n\) at a Band-2 prime
has representative \(S_j(-2)\) modulo p, up to a nonzero square.
Indeed \(p^e F_n\equiv(X+X^2/2)^{p^e}\), and the reversed
resultant has sign + since j−1 is even. Its scalar factor
\(2^{1-j}\) is square, and the Frobenius power on the base residue
does not change the value. Replacing \(p^e\) by the lcm of
denominators L_n changes the result by a unit to an even power.
The products \(A_s=\operatorname{Res}(S_s,L_n F_n)\) and
\(J_s=\operatorname{Res}(S_n,L_n F_n)\) are positive integers,
and J_s is in the rational discriminant squareclass.
The complementary packet is \(B_s=J_s/A_s\), also integral.
We use \(p\nmid s\) so a negative J bit is a full local witness.

Let x=−2 in the residue field at any selected probe. Because
x^m=1, exponents of x can be reduced modulo m even when the chosen
representative is negative. With \(S_a(x)=(x^a-1)/(x-1)\)
extended to integer a, the values \(S_1=1,\ S_2=-1,\ S_4=-5\)
hold, and \(S_{-a}=-x^{-a} S_a\). Every odd prime ℓ≤Y is
square at the probe by \(p\equiv-1\bmod\ell\) and quadratic
reciprocity, since \(p\equiv3\bmod4\). In particular 5 is square.
Also −1 is nonsquare and x is square. The following table lists
the exact nonzero sign bits (0=square, 1=nonsquare):
\[
\begin{array}{c|rrrr}
s\bmod m & 1 & -1 & 2 & -2\\ \hline
(A_s,J_s)&(0,0)&(1,0)&(1,1)&(0,1).
\end{array}
\]
All four classes are reduced and distinct for large m; note
m has no prime divisor ≤Y. CRT puts each prescribed pattern
on its own unit class modulo D. For s=aq, use \(a^{-1}\) modulo
each m_i. Intersect with the fixed reduced progression mod Q,
coprime to D by the \(K_0\) condition (D is odd), to get one
class modulo QD. At root scale T comparable to sqrt(N)/a,
choose E large enough that \(QD\le T^\eta\) and
\((QD)^{3/2}\le T^\epsilon\). One can then apply (1) to the root
interval, with a slightly smaller fixed exponent above 32/37 and using its right endpoint instead of T (they are
comparable). Also q is larger than all selected p_i and all
fixed factors of a, so p_i∤s. This proves the per-pattern counts.
For all odd integer roots instead, CRT lattice counting alone
does the job when the interval is sufficiently longer than D;
if \(p_i\mid D\), the root unit class already avoids it, and
otherwise p_i-divisible roots remove only a fraction \(1/p_i\)
and one rounding error on that progression.

## Actual rational support, and multiple prime boxes

The integers \(A_s,J_s\) are odd: at 2 their leading normalized
polynomial is a monomial \(X^{2^e}\) and the root product in either
packet is a unit. Thus the character of each integer at a detector
is a linear combination over F₂ of the parity rows of its actual
rational prime valuations, and every coefficient at a prime
≤Y can be omitted. If the observed J column has a nonzero bit,
some actual valuation outside the cutoff is odd. If the observed
(A,J) rows have rank two, the actual parity rows outside the cutoff
must span dimension two as well (the change from J to B is
invertible). This is not an assertion that two odd primes survive
in J; one row can cancel between A and B.

More generally let \(s=q_1\cdots q_k\), q_j distinct primes in
disjoint boxes with \(q_j\asymp N^{1/(2k)}\), widths comparable
to their centers and whose product squared lies in the strict-Q3
block throughout. Use the k independent packets
\(A_j=\operatorname{Res}(S_{q_j},L_nF_n)\) and the full J.
The prime conductor packets are pairwise disjoint and the
complement to their product is integral. At each detector,
if the prescribed J bit is zero, choose all \(q_j\equiv\pm1\bmod m\);
if J is one, choose one \(q_j\equiv\pm2\bmod m\) and all others
\(\pm1\). Then \(s^2\equiv1\) or 4 modulo m as needed, and the
independent ± choices set every \(A_j\) bit arbitrarily. Taking
r≥k+1, prescribe the independent rows. Each prime box now
has its own reduced CRT class mod D; make E sufficiently large
(in terms of fixed k,ε) to apply (1) at these smaller scales
and keep the product of the \(D^{3/2}\) losses below \(N^\epsilon\).
This proves the multivariate count and actual rank claim.
One may use subintervals of each box of width ≥its center^γ
with the corresponding product of lengths in the lower bound.
No Gaussian condition on the shifted halves is required in this
argument.

## Shorten the prime-root windows by avoiding one conductor

The construction above gives the stated count directly for
γ>32/37. Here is the refinement to **any γ>7/12** (and a better
modulus loss \(D\) rather than \(D^{3/2}\)); only the root
intervals are shortened, not the detector pockets.

Before selecting any detector, put \(U=N^{2/E}\) as an upper bound
for all final root moduli \(QD\), for large N. This uses \(L\ge4\)
and the slack between \(L/(L-1)\) and 2, so fixed Q is absorbed.
The [Landau–Page theorem, e.g. Ford–Green–Konyagin–Maynard–Tao,
*Long gaps between primes*, Lemma 7.1](https://arxiv.org/pdf/1412.5029)
gives at most one primitive real character of conductor \(q_0\le U\)
having a real zero above \(1-c_{\rm P}/\log U\), with \(c_{\rm P}>0\)
absolute. If such a conductor exists, it has a prime divisor
\(\ell_0\nmid Q\) for large N: otherwise it belongs to a fixed
finite set because primitive real conductors are squarefree at
odd primes and their 2-part is at most 8. These finitely many
characters are excluded from the shrinking range by the effective
fixed-conductor zero bound. If \(\ell_0=2\), D is already odd.
If an odd \(\ell_0\) divides \(K_0\), (2) already avoids it.

For an odd \(\ell_0\) not dividing \(K_0\), we arrange
\(p_i\not\equiv1\bmod\ell_0\) at **every** stage. Inductively it
does not divide the current modulus M. Shrink the constants of the
hierarchy at outset so \(M\le x^{\eta_0/4}\), where \(\eta_0\)
is admissible in (1) at a fixed detector exponent \(>32/37\).
If \(\ell_0\le x^{\eta_0/4}\), append the compatible condition
\(p_i\equiv-1\bmod\ell_0\) and use (1) at modulus
\(M\ell_0\le x^{\eta_0/2}\). Otherwise apply (1) to the original
class and discard the at most \(h/(M\ell_0)+1\) integers in
its forbidden class. The ratio of this upper bound to the prime
lower bound in (1) is
\[
  O\left(\frac{\sqrt M\log x}{\ell_0}
       +\frac{M^{3/2}\log x}{h}\right)=o(1).
\]
So the selection always remains possible; it uses the worst
exceptional-zero estimate at the **detector** stages.

The final modulus \(QD\) is therefore not divisible by \(q_0\).
Any real zero relevant to that modulus comes from a primitive real
character of conductor dividing \(QD\); induction of a character
does not add any real zero near 1. By Page it lies below the
chosen bound. Also \(\log(QD)\ge\log m_r\ge\frac13\log U\)
for large N because the top probe is comparable to \(N^{1/E}\).
The uniform logarithmic zero-free bound required in
Thorner–Zaman Remark 1.3 consequently holds with, for example,
\(c_2=c_{\rm P}/3\). That remark permits \(\lambda=1\) and
\(\theta=7/12\) in their theorem. Choose E large enough
for the new relative-error constant and for
\(QD\le T^\epsilon\) at the root scale in question.
Apply the theorem at a fixed exponent strictly between 7/12
and γ (to absorb the fixed shift from T to the right endpoint),
and with a sufficiently smaller modulus exponent to meet its
main term threshold. This gives
\(\gg H/(\varphi(QD)\log T)\) primes in the selected root class,
with no \(D^{1/2}\) exceptional loss. The same single conductor
can be avoided for several prescribed prime boxes by taking
Q to contain their finite fixed progression moduli; the top
scale and the logarithmic comparison are unchanged.
This refinement keeps the cutoff and the number of scales
stated above, after possibly reducing their constants.

## Exact anchor and verification limits

The checked data at K=7200 uses depths 24 and 6, probes of
300 and 1200 bits and a **1084-digit prime root**. Both probes
are square on all odd primes ≤101, and the observed rows
(A,J) are (1,1) and (0,1), forcing actual rank two above 101.
The three primality certificates only need one known prime
power \(L>\sqrt{p}\) in each \(p-1\): the Pocklington witness
order at any prime factor r has the entire ℓ-primary order
of \(p-1\), hence is divisible by L and forces r>\sqrt p.
There is no claim to identify the actual above-cutoff primes.

Lean verifies the band inequalities, geometric exponent budget,
reciprocal exponent algebra, row choices and rank implication.
It proves the single-prime-power Pocklington criterion by projecting
to a smallest prime divisor, and kernel-checks the three large
primality certificates, cutoff primorial, anchor CRT and Euler bits.
The finite anchor uses directly tested pockets, not an assertion
that its depths satisfy the sufficient analytic constants.
The analytic theorem and finite-field/discriminant linkage are
paper proofs. Python independently checks the finite certificates.

    python3 Yamamura/Research/check_hierarchical_large_support.py
    python3 scripts/verify.py

The --generate option regenerates the finite anchor, not the
asymptotic theorem, and does not use probable primality as proof.
The fundamental remaining obligation is a witness at every
prescribed odd-square degree, not a larger family of certificates.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.HierarchicalLargeSupport`, `Yamamura.Research.HierarchicalLargeSupportAnchor` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,216 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.HierarchicalLargeSupport` and `.HierarchicalLargeSupportAnchor` compile under Lean 4.36 and are kernel-checked: the hierarchy geometric budget, signed exponent rows, abstract rank criterion, the kernel-verified Pocklington primalities of both probes and the 1,084-digit prime root, CRT/band/Euler arithmetic at the K=7200 anchor. Registered as graph nodes `hierarchical-large-support-input` and `hierarchical-large-support-anchor-input`. The analytic prime estimates and resultant link remain unformalized.
