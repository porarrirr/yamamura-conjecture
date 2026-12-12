# Mixed signs and a growing upper collision gap for composite squares

[Scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7649056244).
Refs #744, #747, #749, #752. Mathematical exploration, not the
endpoint. The main issue in passing to a composite conductor is
that residue order dividing two has *four* possibilities.

## Statement

Fix any finite forbidden prime set \(S\). There are infinitely
many strict-Q3 degrees \(n=(uv)^2\), with distinct primes
\(u,v\equiv3\bmod8\), and integers \(K\gg\log n\),
\(K+2<\min(u,v)\), such that:

1. All eight actual nonidentity cyclotomic packet squareclasses
   at conductors \(u^iv^j\), \(0\le i,j\le2\), are independent
   and units at \(S\).
2. Neither \(u-1\) nor \(v-1\) has an odd prime divisor \(\le K\).
   No rational prime \(n<p\le Kn\) is \(\pm1\bmod n\).
3. At an unramified prime \(p\le n\) with short leading harmonic digit
   \(b=\lfloor n/p^a\rfloor\le K+1\), the top rational packet's
   valuation is even. At a prime \(n<p\le Kn\) with
   \(\operatorname{ord}_n(p)\le K\), the same is true. More
   strongly, in either sector, at places split in
   \(E=\mathbb Q(\sqrt{uv})\), the actual upper relative norm
   \(N_{\mathbb Q(\zeta_n)/E}(L_nF_n(\zeta_n))\) is a unit
   at both branches.

Thus neither shared odd parity involving the primitive packet
nor a quadratic branch-difference effect from that packet can
occur in these sectors. The below-degree window includes
\(p\le K+2\) and \(n/(K+2)<p\le n\).
Other packet pairs, high-order upper contacts outside
these cuts, and the full pointwise problem are not resolved.

## The order-two alternative is inert, not split

For \(p\nmid uv\), the upper residue degree \(f\) is
\(\operatorname{ord}_n(p)\). It divides
\(\operatorname{lcm}(u(u-1),v(v-1))\).
Both factors have 2-primary part two and no odd prime
divisor \(\le K\), so \(f\le K\) forces \(f\in\{1,2\}\).
Below degree an actual upper contact forces \(f\le b-1\)
from the degree of the leading digit \(H_b(X)/X\); a contact
over the short digit is therefore again in this sector.
The degree primes \(u,v\) are excluded from the general short-digit assertion.
They are also outside both displayed numerical windows: both are
larger than \(K+2\) and less than \(n/(K+2)\).

When \(f\mid2\), the residues at \(u^2,v^2\) are independently
\(\epsilon_u,\epsilon_v\in\{\pm1\}\).
The field discriminant of \(E\) is \(uv\). Since both degree
primes are \(3\bmod4\), quadratic reciprocity shows that the
quadratic character of \(p\) for \(E\) is
\[
 (p/u)(p/v)=\epsilon_u\epsilon_v.
\]
If the signs differ then \(p\) is inert in \(E\), and its norm
valuation is a multiple of two; there are no two split labels
whose depths can differ. If the signs agree, \(p\) lies in one
of the two global classes \(\pm1\bmod n\). Below degree these
contain no prime (since \(n-1>2\) is even), and above degree
they are excluded by the cover. This argument does not
identify all four CRT classes with the two global sign classes.

## A pointwise multiquadratic form for more prime factors

Let an arbitrary prescribed \(n=s^2\) have \(s\) divisible by the
distinct primes \(q_1,\ldots,q_t\), all \(3\bmod4\), with repeated
powers allowed. Suppose each \(q_i>K\) and \(q_i-1\) has no odd
prime factor \(\le K\). In the same short-digit setting, or when
the top residue degree is \(\le K\) above the degree, the same
argument gives order dividing two modulo \(n\). There are now
\(2^t\) independent local CRT signs. The field for this test is
\[
 E^\dagger=\mathbb Q(\sqrt{q_1q_2},\ldots,\sqrt{q_1q_t})
 \subseteq\mathbb Q(\zeta_n).
\]
Its displayed independent quadratic characters at the prime are
\(\epsilon_1\epsilon_2,\ldots,\epsilon_1\epsilon_t\).
They all equal 1 exactly when all signs agree, i.e. only for
the two global classes. Otherwise Frobenius in this
multiquadratic field has order two, so its primes have even
residue degree and the top rational valuation is even.
Thus below degree, or above it with a \(\pm1\) exclusion, the
top relative norm is a unit at every place split in this entire
field in the tested sectors. This is a fixed-degree criterion
whenever its hypotheses hold. In particular one cannot use just
one quadratic field for three or more prime factors: a nontrivial
character on the \(2^t\) sign patterns has kernel \(2^{t-1}>2\).
We do not claim a full-rank infinite construction for every
number of prime factors here.

## Independent actual cells and the growing progression

In Band 2 at an auxiliary prime \(r\), impose
\(u\equiv3,\ v\equiv11\bmod(r-1)\).
The eight characters in the geometric packet calculation
of #744 are then those of the fixed atoms
\(\Phi_{2\cdot3^i11^j}(2)\) for \((i,j)\ne(0,0)\).
Outside 3 and 11 a prime dividing one such atom cannot
divide any other: the order of 2 at it is exactly that
atom's cyclotomic index by separability. Seven atoms
remain nonsquares on stripping 3 and 11, by exact
consecutive-square comparisons of these fixed integers.
The exceptional atom is \(\Phi_6(2)=3\), whose character
is free via \(r\bmod4\) while \(r\equiv2\bmod3\).
Thus arbitrary independent rows are realizable by
CRT with \(r\equiv2\bmod3,5,11\). All divisions are valid
by avoiding the finitely many atom factors; monicity and even
packet degree kill the unit power in the harmonic normalization.

Pick the probes at one nonintegral Q3 real reference as in
#744, with Band 1 at \(S\) and Band 2 at the probes.
Writing \(A=\operatorname{lcm}(r_i-1)\), the two rank
progressions are \(u\equiv3,\ v\equiv11\bmod A\).
Adding \(u,v\equiv3\bmod8\) is compatible, and no odd
prime of this fixed modulus divides either \(u-1\) or \(v-1\):
3 and 5 do not divide \(A\), whereas the differences are
2 and 10. The class is reduced since also \(11\nmid A\).
Impose \(u,v\equiv-1\bmod\ell\) at all remaining small odd
primes \(\ell\le K+1\). Then \(n\equiv1\bmod\ell\)
and the same covering of \(kn\pm1\) as in #747 works
except for fixed-support smooth \(k\pm1\).
Choose polynomial-size distinct auxiliary primes for those
exceptions exactly as in #747. Impose \(uv\) equal to a
chosen nonzero solution of \(k(uv)^2\pm1=0\) at each
exceptional prime.

Choose \(u\) first in a fixed-ratio interval at log-size
\(C_1 K+O(1)\) in its reduced fixed and small-prime class;
the exceptional prime constraints are assigned to \(v\)
after \(u\) is known. At fixed \(u\), the resulting reduced
class for \(v\) still has log modulus \(O(K)\).
The ramified primes are excluded as stated above; there is no
need to include a varying degree-prime clock in the recurrence.

With only fixed probes and fixed prime clocks, the rank
windows in \(\log n\) have bounded gaps and fixed positive
width. Substitute \(\log n=2\log u+2\log v\) and select a
window at \(\log v=C_2K+O(1)\).
The fixed-ratio interval consequence of the
[Thorner–Zaman relative-error PNT](https://arxiv.org/abs/2108.10878)
as in #747 places both primes in their required reduced
classes, with \(C_1,C_2\) sufficiently large.
This keeps \(\log n=O(K)\) and all rank/roughness/cover
conditions on the same \(n\).

## Replay and limits

Run python3 Yamamura/Research/check_mixed_rough_quadratic_gap.py
(Python 3.12, SymPy 1.14). The exact eight seed evaluations
agree with independent cyclotomic polynomials; the script
also computes a common Q3 rank-eight *reference size* and a
2499-bit actual strict-Q3 degree with this same rank-eight matrix, a
split gap through 10n, and both 625-bit multipliers Pocklington-certified.
It verifies the multiquadratic sign kernel through eight axes and all four
CRT sign and inertia cases for \(57^2\) and \(473^2\).
For instance 7219 has order two at \(57^2\), signs
\((+1,-1)\), and is inert in \(\mathbb Q(\sqrt{57})\).
Lean checks the seed square gaps and the order-two arithmetic,
not the prime distribution, harmonic norm link, or final conjecture.
First unresolved: force a full odd witness at every prescribed
degree, rather than only exclude a sector on constructed degrees.
