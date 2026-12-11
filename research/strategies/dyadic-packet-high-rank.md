# Eight independent actual packets above explicit prime cutoffs

Refs #1, #202, #284, #599, #606, #607. Exploration, no fixed target,
result, proof graph, workflows, verifier or toolchain changes.

## Main outcomes

* At the exact strict-Q3 degree $n=19^{128}$, eight nested rational
  packets are squareclass-independent **after deleting every prime
  at most 3617**. Equivalently, eight disjoint packets are independent
  there. At least eight **distinct** rational primes above 3617 carry
  independent odd-valuation rows, and at least one such prime has an
  odd valuation in the full rational discriminant. None of these
  rational primes is identified by this argument.
* At $n=11^{128}$ an independent panel proves the analogous rank eight
  beyond 680. The rank detected by this type of probe drops to seven
  when 683 is permitted in the nuisance span: the first geometric
  coefficient is exactly 683. This is a limitation of the detector,
  not an upper bound on the actual prime support.
* The $19^{128}$ panel also gives a set of strict-Q3 blocks with bounded
  gaps. Along them, for prime bases $q$ of degrees $n=q^{128}$, a
  relative fraction $1-2^{-25}+o(1)$ have an odd full discriminant
  valuation above 3500 by this panel, and a relative fraction
  $\prod_{j=0}^{7}(1-2^{j-25})+o(1)$ have rank eight above 3500.
  These are separate statistical assertions, **not** a pointwise result.

## Genuine packets and normalization

Let $t\ge2$, $q$ an odd prime, $m_j=q^{2^j}$ for $j=0,\dots,t-1$ and
$n=m_{t-1}$, an odd square. Write $S_m=(X^m-1)/(X-1)$,
$L=\operatorname{lcm}(1,\dots,n)$, and
$$
 A_j=\operatorname{Res}(S_{m_j},L F_n),\quad
 B_0=A_0,\quad B_j=A_j/A_{j-1}\quad(1\le j<t).
$$
These are actual integer resultants; $S_{m_{j-1}}$ divides $S_{m_j}$.
The nonidentity roots come in conjugate pairs so these integers
are positive whenever the ranks below are defined; nonvanishing
will follow from the nonsingular probes. The $A$ and $B$ rows
are related by an invertible triangular change of basis over
$\mathbb F_2$. Here $A_{t-1}$ differs from the rational
discriminant by a positive rational square, since $F_n'=S_n$,
$n$ is an odd square, and the scale $L^{n-1}$ is square.

For a prime $p\equiv3\bmod8$ in leading Band 2, write $e$ for the
depth, $r=-2\bmod p$ and $d=\operatorname{ord}_p(r)$. The leading
reduction of $p^eF_n$ is $(X+X^2/2)^{p^e}$. As in #607,
for every odd $m=m_j$, the angular resultant is, up to a nonzero
square, exactly
$$
 S_m(r)=\frac{r^m-1}{r-1}.
$$
Indeed evaluate $S_m$ at the two roots $0,r$ of the harmonic
quadratic, with square scaling $2^{1-m}$ and sign $+1$.
Frobenius fixes the resultant in the prime field. Replacing
$p^e$ by $L$ introduces only a unit to an even power. The
probes below have $q$ a unit modulo $d>1$, so every $m_j$ is
a unit there and all angular units are nonzero. Finally every
$A_j$ is odd: at 2 the leading scaled harmonic is a monomial
and $S_{m_j}(0)=1$.

## The triangular orbit of all $2^t$ signs

Suppose a unit $\zeta$ modulo $d$ satisfies
$\zeta^{2^{t-1}}\equiv-1\bmod d$ and $\zeta^{2^t}=1$.
For a fixed unit $u\bmod d$, vary the base over the orbit
$u\zeta^k$, $0\le k<2^t$. The eight-sign case is $t=8$,
but the following law holds for any such $t$. If $k_1\ne k_2$,
put $v=v_2(k_1-k_2)$ and take the row coordinate $j=t-1-v$.
Raising the bases to $2^j$ multiplies their ratio by the
half-turn: $\zeta^{(k_1-k_2)2^j}=-1$. Thus the exponents
$m_j$ are opposite modulo $d$. Since $r$ is a square and
$-1$ is not, the identity $S_{-m}(r)=-r^{-m}S_m(r)$ negates
the $j$-th sign. The associated $t$-bit rows are distinct.
The orbit has size $2^t$ and therefore has **every sign pattern
exactly once**. For a prime period $d\equiv1\bmod2^t$ this
$\zeta$ exists by cyclicity of $(\mathbb Z/d\mathbb Z)^\times$.
This proves coordinate independence within a detector, not
only one marginal balance.

For detectors with pairwise coprime such periods, CRT on reduced
classes makes the matrix uniform. A fixed panel valid in one strict
Q3 block remains valid on a bounded-gap sequence of blocks by compact
torus recurrence: the common Band-2 inequalities are strict at the
seed, they give an open neighborhood in the rotation by
$(\log_{p_i}2)_i$, and finitely many inverse translates cover the
orbit closure of the seed. No reciprocal-logarithm independence
is needed. For $q$ prime sufficiently large, it is a unit in each
coordinate; fixed-modulus prime equidistribution gives the same
limiting matrix distribution for prime bases in the returned blocks.
Here both the number of probes and the product of periods are fixed.

## Projecting out a forbidden prime span

Let $c_\ell$ be the vector of Legendre sign bits of $\ell$ over the
$R$ detector primes. Take $V_S$ to be the $\mathbb F_2$-span of these
columns for the finitely many excluded odd rational primes $S$.
Every angular sign column of an actual packet is the sum of
$c_\ell$ weighted by actual valuation parity. The detector primes
cannot divide the normalized packets in the nonsingular case above,
and 2 is absent. Consequently the **rank of the observed packet
columns modulo $V_S$** is a lower bound for the rank of the
actual parity matrix restricted to primes outside $S$. In particular
full rank $t$ implies that every nonempty product of the $t$
disjoint packets has at least one odd-valuation prime outside $S$.
There are at least $t$ distinct outside primes, with independent
rows across the packets. This does not say all those primes have
odd valuation in the full product.

For prime bases in the recurrent blocks let
$\lambda=R-\dim V_S$. The uniform matrix statement gives independent
uniform packet columns in the $\lambda$-dimensional quotient.
Hence the exact limiting rank-$t$ fraction is
$\prod_{j=0}^{t-1}(1-2^{j-\lambda})$ when $\lambda\ge t$; the exact
limiting fraction in which the full column is nonzero modulo
$V_S$ is $1-2^{-\lambda}$. At smaller quotient rank another proof
may still detect a prime outside $S$; these are certifying events,
not exact actual support counts.

## Exact panels and test limitations

At $q=19$, $t=8$, $K=543$ and common depth $e=16$, the checker
selects the first 512 primes in the certified pocket
$3\cdot2^K/5\le p^{16}\le 7\cdot2^K/10$ of form $p=2d+1$,
with $d$ prime, $d\equiv1\bmod256$. They are distinct, as are their
periods $d$, and trial division independently certifies both lists.
The column span for primes up to 3617 has dimension 504; after the
eight packet columns its dimension is 512. Independent dual
certificates annihilate every forbidden prime column and isolate
the eight packet columns. Adding prime 3623 raises the nuisance
dimension to 505, so this *fixed panel* then has quotient dimension
seven, irrespective of the ranks of the actual packets. At
cutoff 3500 it has nuisance rank 487 and quotient dimension 25,
giving the recurrent fractions recorded above.

At $q=11$, $K=442$, $e=14$, 256 probe primes give nuisance rank
121 and augmented rank 129 at cutoff 680. For each such Band-2
prime, the first packet's sign is the symbol of
$S_{11}(-2)=(2^{11}+1)/3=683$. If 683 is included in the forbidden
span, this specific column projects to zero; the exact quotient
rank on this panel is then seven. This obstruction concerns
what Band-2 signs can prove about the first packet, rather than
absence of other odd-valuation primes in that packet.

## Arbitrary packet rank in every block in a different root family

The high two-adic-order panel is not necessary when the root
has multiple independently varying prime factors. Fix $k\ge2$,
and choose $k$ disjoint intervals $[c_i T,d_i T]$ for prime
variables $q_i$, where $T=N^{1/(2k)}$ and the fixed constants
satisfy $\sqrt{3/2}<\prod_i c_i<\prod_i d_i<\sqrt{7/4}$.
Then $n=(q_1\cdots q_k)^2$ lies in the strict Q3 block and
the prime tuples give distinct degrees. There are
$\asymp\sqrt N/(\log N)^k$ such degrees in each sufficiently
large block. For any fixed forbidden prime set $S$, **almost all
of these degrees in every block have $k+1$ independent actual
parity rows beyond $S$**.

To see this, use the fixed-size coprime Gaussian panel of #584
in the common Band-2 pocket of #607, with probes chosen to make
the primes of $S$ quadratic residues. At a probe with odd
period $d$ and $c^2=-1\bmod d$, record the $k$ signs at
$S_{q_i}(-2)$ and the full sign at
$S_{(q_1\cdots q_k)^2}(-2)$. On unit tuples, independent
negations of the $q_i$ flip their own first $k$ bits and leave
the full bit fixed. Multiplication by $c$ in the first
coordinate flips the full bit, irrespective of its effect
on the first bit. This is a free action with $2^{k+1}$
elements ($c^2=-1$ supplies the first negation), and every
row occurs once per orbit. CRT across the probes, followed by
Siegel-Walfisz in each prime box at its polylogarithmic modulus,
thus gives the same uniform matrix argument as above. For
fixed $R$ probes the limiting full-rank fraction is
$\prod_{j=0}^{k}(1-2^{j-R})$; let $R$ grow only after fixing
the desired accuracy. Passing from the full column to the
complement of the disjoint $S_{q_i}$ columns is an invertible
basis change. This assertion is relative to these product
boxes, not all integers with $k$ prime factors and not
individual specified roots. An exact independent four-packet
anchor is $(7\cdot11\cdot17)^2$, with exact 16-element orbit
checks at 32 actual probes.

Replay:

    python3 Yamamura/Research/check_dyadic_packet_high_rank.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The Python script verifies the detector primalities, 6,144
independent small-polynomial resultants, 40,960 orbit samples,
the full observed dimensions and explicit dual annihilators.
Lean checks the half-turn and fixed higher turns, inversion of
the sign, the exact modular residues at eight independent
anchor probes, and explicit linear combinations producing
the eight standard bits. The written linkage is needed to
pass from those modular computations and exact quotient
certificates to rational valuation statements.

First unresolved obligation: find such a surviving full negative
coordinate for each prescribed odd square degree, not merely
the exact anchors or the recurrent family of power degrees.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.DyadicPacketHighRank` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,214 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.DyadicPacketHighRank` compiles under Lean 4.36 and is kernel-checked: dyadic half/higher turns, inverse flips, exact modular sign bits, and the eight standard-basis combinations at the 19^128 anchor. Registered as graph node `dyadic-packet-high-rank-input`. The analytic linkage, quotient computations, and multivariate sign law remain unformalized.
