# Dual character certificates for a full strict-Q3 packet family

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7589748726)),
#312, #412, #582 and #583. Target, result, graph, toolchain and verifier
are unchanged.

## What is certified

Take exactly the prime roots \(q\) satisfying
\(3\cdot2^{24}/2\le9q^2<7\cdot2^{24}/4\).
The actual base/lower/upper conductor packets correspond to
\(S_9(X),\Phi_q(X^9),\Phi_{q^2}(X^9)\); they exhaust the geometric
resultant of \(F_{9q^2}\). The program audits each packet's possible
odd valuations at every prime \(p\le n=9q^2\), and tests **every**
nonempty packet mask against a dual quotient certificate. The
objective is independent parity columns on primes strictly above
\(n\), not just nonzero discriminant. An independent system of
three columns has three distinct independent parity rows and some
row odd in the full discriminant. The primes themselves need
not be located.

**Result: all 16 prime roots in the stated block have rank three
above the degree.** The roots are 1693, 1697, 1699, 1709, 1721,
1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801.
This extends #583's single root 1709 to the whole block for
\(A=9\), fifteen further degrees. The degree range in this family
is 25,796,241 through 29,192,409. Every one of the 112 nonzero
masks has an exact separating character combination. The base
audit covers 27,290,488 prime/degree pairs above the square root
(including Band 1, which is automatically a unit) in addition to
the small-prime folds. Tower arithmetic performs 67,294 lower
and 38 upper remainder/gcd tests; all other cases are treated
by the screening arguments or the special prime \(q\) check.
No odd upper candidate was left for this particular finite family.

## Sound dual certificate with unknown low parities

Fix any probes at which the three integral packet norms are units.
A prime \(p\) different from those probes has a fingerprint \(v_p\)
whose coordinates are its Legendre bits at the probes. For a
packet mask \(m\), let \(t_m\) be the bitwise sum of the measured
signatures of the selected packets, after correcting any *known*
small odd factors. Let \(E_m\) be the union of their remaining
possible small odd prime supports. No assumption is made about
which primes in \(E_m\) actually have odd valuation. If the masked
above-degree product were square, \(t_m\) would be a linear
combination of \(v_p\) for \(p\in E_m\). It suffices to exhibit a
bit vector \(y\) such that
\[
  \langle y,t_m\rangle=1,\qquad
  \langle y,v_p\rangle=0\quad(p\in E_m).
\]
These two conditions are checked directly after exact binary
elimination. They amount to multiplying a selected set of character
probes to cancel every possible nuisance prime with no need to
resolve its actual parity. Different masks may use different
character combinations; every nonzero mask being excluded certifies
rank three. For \(m=7\) it directly certifies a full-discriminant
odd row above the degree. Unlike a choice of three fixed probes,
this construction adapts the projection without guessing small
valuation bits.

## Complete support audit

For odd \(n=9q^2\), \(F_n'=S_n\) and
\(\operatorname{disc}(F_n)=nL^{-(n-1)}\operatorname{Res}(S_n,LF_n)\)
with \(L=\mathrm{lcm}(1,\ldots,n)\); the prefactor is a rational square.
At a prime \(p\) with leading height \(e\), normalize by \(w=p^e\).
The residue of \(wF_n\) is \(H_b(X^w)\), \(b=\lfloor n/w\rfloor<p\),
\(H_b=\sum_{i=1}^b X^i/i\). Frobenius permutes the roots including
multiplicities and the monomial factor is a unit. In all three
packets a unit can therefore be tested by the reduced band and
the appropriate monic cyclotomic packet. Multiplication by \(L/w\)
does not affect \(p\)-adic valuation or the angular character:
each packet degree is even.

- **Base (conductors 3 and 9).** For \(p\le\sqrt n\), fold the
  normalized coefficients modulo \(p^t\), \(t=1,\ldots,4\),
  by their nine cyclic coordinates. Terms with denominator
  gap at least \(t\) vanish. Whenever a nonzero residue is found, it
  gives the exact valuation; an unresolved case is included as
  unknown, not counted as even. For \(p>\sqrt n\), \(e=1\).
  Reuse the exact integer band norms of
  \(L_bH_b\bmod X^9-1\), with \(L_b=\mathrm{lcm}(1,\ldots,b)\).
  Every prime in the corresponding leading interval is tested
  for divisibility by that norm. A nonunit is included as unknown.
  The cubic and quadratic fold is checked against independent
  exact resultants on sampled band integers.
- **Tower packets.** At \(p\ne q\), an odd contribution from a
  prime ideal on a \(q^j\)-containing conductor requires
  \(h=\mathrm{ord}_q(p)\) odd and residual degree at least
  \(d=\mathrm{ord}_{q^j}(p)\le b-1\).
  At \(j=2\) the order is \(h\) or \(hq\) by the lift, and at
  \(j=1\) it is \(h\). If \(p\equiv2\bmod3\) the conductors
  divisible by 3 have even residue degree, so only the pure
  polynomial \(\Phi_{q^j}(X)\) is checked; otherwise use the
  whole packet \(\Phi_{q^j}(X^9)\).
  Compute its remainder modulo \(H_b/X\) by a binary geometric
  sum, and include any nonconstant gcd as unknown in that
  column. At \(p=q\) the reduction has only roots of \(X^9-1\)
  in both packets; the special gcd is checked, and if nonconstant
  its prime is included in both possible supports. At \(p=3\)
  the test keeps the full reduced packet, rather than excluding
  it through an unramified assumption.

The C++ remainder uses exact GMP limb-packing for polynomial
products and Newton inversion of the reversal. Since the band
degree is less than \(p\), and for the audited degrees
\(b p^2\le np\le n^2\), no coefficient can carry across a 64-bit
limb. The terminal gcd is ordinary Euclidean arithmetic. The
sieve exhausts the complete range \(p\le n\) once per root,
then the order and degree criteria exclude irrelevant cases.

## Probes, verification, and scope

The program tries fixed probes 59 and 227, when they are units,
and a deterministic collection of primes in the interval of each
leading band \(b=2,\ldots,12\). Their angular values come from the
same normalized geometric resultant; the largest band calculation
at these probes has tiny degree. The packet polynomial values
are computed using finite-field geometric sums modulo a monic
copy of \(H_b/X\). The scalar and resultant-switch signs are
trivial because all packet degrees are even and the monomial
factor's resultant is 1. Nonunit probes are discarded.

    g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/check_packet_rank_family_towers.cpp -lgmpxx -lgmp -o /tmp/packet-towers
    python3 Yamamura/Research/check_packet_rank_family.py /tmp/packet-towers
    lake env lean Yamamura/Research/PacketRankFamilyDual.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The normal Python command runs the executable for each root and
asserts all seven masks. An optional second argument supplies an
already-generated stdout directory for inspection only; a third
argument ending in .lean regenerates the packaged
PacketRankFamilyMasks.lean from those verified observations.
Lean checks the abstract elimination of any actual subset of the
low support under the annihilating character, and kernel-checks
all 112 packed target/low/dual dot products. The supports,
finite-field observations, and cyclotomic valuation transfer are
separate exact computation and written mathematics. No uniform
asymptotic or final conjecture claim follows from the finite audit.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PacketRankFamilyDual`, `Yamamura.Research.PacketRankFamilyMasks` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,198 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.PacketRankFamilyDual` and `Yamamura.Research.PacketRankFamilyMasks` compile under Lean 4.36 and are kernel-checked: the abstract high/low annihilation lemma and all 112 packed dual character tests excluding every nonzero packet mask. Registered as graph nodes `packet-rank-family-dual-input` and `packet-rank-family-masks-input`. The valuation-transfer and exhaustive support search remain unformalized.
