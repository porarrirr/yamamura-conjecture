# A branch-level mod-four exclusion in the hard quadratic orientation class

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7648983751).
Related #719, #739, #744, #747, #749. Mathematical exploration.
This is not a contradiction to the square hypothesis for all q.

## Result

For any fixed finite prime set \(S\) there are infinitely many
strict-Q3 \(n=q^2\) with \(q\equiv41\bmod48\)
(in particular \(q\equiv17\bmod24\), the real quadratic
orientation of #719). On these same degrees:

* the actual pair of cyclotomic packet squareclasses is independent
  and both packets are units at \(S\);
* there is an integer \(K\gg\log q\), \(K+2<q\), such that no odd
  prime \(\le K\) divides \(q-1\), and no prime
  \(n<p\le Kn\) is \(\pm1\bmod q^2\);
* consider the actual upper relative norm into
  \(E=\mathbb Q(\sqrt q)\). At every rational split prime \(p\)
  with \(p\le n\) whose leading harmonic digit is \(b\le K+1\),
  **both upper branch depths are multiples of four**. The same
  holds in \(n<p\le Kn\) when
  \(\operatorname{ord}_{q^2}(p)\le K\).
  In particular the below-degree assertion holds throughout
  \(p\le K+2\) and \(n/(K+2)<p\le n\), and there is no shared
  odd rational valuation at these split places.

This is a statement about the actual relative branch depths, so
their **difference**, not merely the parity of the upper rational
norm, is zero modulo four. In the tested windows a possible
difference-two mark comes entirely from the lower layer, and the
direct and reflected orientations give the same flag. A lower
same-layer contribution remains possible. Nothing excludes a
large-order shared prime in the above-degree window or an
unrestricted prime outside the windows. The conclusion concerns a
class of degrees produced by simultaneous construction, not every
prescribed \(q\).

## 1. Why odd-support roughness has a mod-four consequence

Use the notation of #719: \(A=L_nF_n\), \(K_i=\mathbb
Q(\zeta_{q^i})\), \(\alpha=N_{K_1/E}A(\zeta_q)\),
\(\beta=N_{K_2/E}A(\zeta_{q^2})\). At \(p\ne q\) split in
\(E\), the local residue degree over either branch of \(E\)
equals the absolute cyclotomic residue degree
\(f_i=\operatorname{ord}_{q^i}(p)\). The ideal norm formula
says each of the two depths of \(\alpha\) (respectively \(\beta\))
is an integer multiple of \(f_1\) (respectively \(f_2\)).
This weighting is important: inferences about rational evenness
alone would not give the branch divisibility in the statement.

For \(p\le n\), neither \(p\equiv1\bmod q^2\) nor
\(p\equiv-1\bmod q^2\) is possible: \(n-1\) is even and \(>2\).
The case \(p=q\) gives unit packets, and \(p=2\) also gives units.
As in #749, an upper contact requires \(f_2\le b-1\),
since the nonzero root must belong to an irreducible factor of
the leading harmonic polynomial \(H_b(X)/X\). Thus at the
short digits in the statement either there is no upper contact,
or \(f_2\le K\). Above the degree the split-window cover already
excludes orders 1 and 2, and the claimed branch constraint is
conditioned on \(f_2\le K\).

Any divisor of \(q(q-1)\) at most \(K\) is a power of two by
roughness and \(q>K\). Excluding 1 and 2 makes it divisible
by four. In fact at a split prime the Frobenius lies in the
index-two subgroup of \((\mathbb Z/q^2)^\times\), so
\(f_2\mid q(q-1)/2\); since \(q=9\bmod16\), the only
remaining small order is **exactly 4**. Moreover \(f_2<q\)
implies \(f_1=f_2\), because the kernel of reduction from
modulus \(q^2\) to \(q\) has order \(q\).
Thus in the small-order sector *both* layers' branch depths
are multiples of four. Above degree neither orientation can
be supplied from that sector, even under a square hypothesis.
Below degree an upper unit at a larger order leaves the lower
depths unrestricted by this argument. Inert primes in \(E\)
cannot be odd in either rational packet and do not carry two
quadratic branch labels.

For upper depths \(c,d\) divisible by four, if the lower
depths are \(a,b\), the two flags
\((a-b)+(c-d)\equiv2\) and \((b-a)+(c-d)\equiv2\bmod4\)
both reduce to \(a-b\equiv2\bmod4\).
If the full rational valuation is even, \(a,b\) have equal
parity and the two content exponents
\(\min(a+c,b+d)\), \(\min(b+c,a+d)\)
both have that same parity. A shared-odd explanation is
therefore impossible at the tested primes, but a pair of
lower odd branches can supply both content flags. This is the
unexcluded sector in #719, not a new square contradiction.

Separately, on the \(q\equiv3\bmod4\) rank-two construction
of #749 (the extra congruence \(q\equiv3\bmod4\) can simply
be imposed), \(q(q-1)\) has 2-part exactly 2. So any
\(f_2\le K\) is 1 or 2 and excluded in the same windows.
This upgrades the absence of odd upper valuations in those
below-degree bands to **absence of every upper contact** in
that different family. The hard \(q\equiv17\bmod24\) result
does not assume a 2-part of size two.

## 2. A rank progression compatible with q = 17 mod 24

The exponent-3 Band-2 probe construction of #739 is not
suitable here: a negative character on its seed 3 while
\(r\equiv2\bmod3\) forces \(r\equiv1\bmod4\), so
\(q\equiv3\bmod(r-1)\) would obstruct the target residue.
Instead use the exponent-5 axis of the Band-2 calculation
from #744. For \(q\equiv5\bmod(r-1)\), at an auxiliary
Band-2 prime \(r\), the packet characters are those of
\[
 \frac{2^5+1}{3}=11,\qquad
 \frac{2^{25}+1}{2^5+1}=1016801=251\cdot4051.
\]
This follows by evaluating the two monic even-degree cyclotomic
polynomials at \(-2\) modulo \(r\), as the actual normalized
leading polynomial is \(X+X^2/2\) up to Frobenius.
All three primes in these two seed numbers are distinct and
the two signs can be prescribed by quadratic reciprocity and CRT,
even with the extra condition \(r\equiv47\bmod60\).
For example fix any nonzero residue modulo 4051, then assign
residues or nonresidues modulo 11 and 251 after fixing the
reciprocity signs. Exclude the finitely many denominator
and seed primes.

Use the fixed-real-reference step of #739: put two such
primes \(r_1,r_2\) realizing opposite unit rows in a common
Band-2 interval of reference degree sizes, with the reference
in Q3 and Band 1 at the pool. The compact logarithmic
recurrence gives fixed-width bounded-gap log windows for
\(q\) after the probes are fixed. Let
\(A_0=\operatorname{lcm}(r_1-1,r_2-1)\).
It has 2-part exactly two and is coprime to 3 and 5.
Consequently \(q\equiv5\bmod A_0,\ q\equiv41\bmod48\)
is one reduced class, and no fixed odd prime dividing
its modulus divides \(q-1\) (odd divisors of \(A_0\) see
\(q-1\equiv4\), and 3 sees \(q-1\equiv1\)).

Now apply the same CRT cover as #747, replacing each
small-prime residue \(+1\) for \(q\) by \(-1\) as in #749.
The covering of \(kn\pm1\) depends only on \(q^2\)
and is unchanged; the exceptional moduli are primes
\(>K+1\). The construction also prevents small odd factors
of \(q-1\). The modulus has log-size \(O(K)\).
The fixed-ratio interval consequence of the
[Thorner–Zaman relative-error PNT](https://arxiv.org/abs/2108.10878)
then places a prime \(q\) in a rank window at log-size
\(CK+O(1)\) for sufficiently large fixed \(C\); see #747
for the exceptional-zero treatment. This establishes the
claimed simultaneous infinite family.

## Exact fixture and replay

At \(q=180740441592181508729\) the two actual probes are
47 and 227; \(q-1=8\cdot22592555199022688591\), with primes
certified by recursive Lucas tests. The prescribed signs
are \((-1,+1),(+1,-1)\), and the complete split covering
through \(10n\) is exact. In this illustrative window the
only possible small-order upper contact at a split
quadratic place has order 4, contributing multiples of
four to *both* branch depths. No claim is made about whether
such a contact actually occurs in the fixture. The packets
are also units through 7: for each of those primes the
nonzero roots of the actual digit polynomial have degree
at most \(b-1\), hence order \(<q\) in their residue fields.

Replay python3 Yamamura/Research/check_rough_quadratic_orientation_gap.py
with Python 3.12, FLINT 0.9 and SymPy 1.14. It checks the rank/CRT
fixture, branch and content parity, and 255 actual short
gcd controls. Lean checks the rough order and orientation
algebra and the fixed arithmetic; the norm linkage and analytic
prime selection are written. The first open point is still to
force a surviving actual full odd valuation for an arbitrary
prescribed degree, including the remaining lower-pair,
higher-order, and distant split sectors.
