# A growing gap in odd residue degrees, with a below-degree exclusion band

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7648824602).
Related #560, #623, #660, #739 and #747. Mathematical exploration on
the fixed target; not a solution of the conjecture.

## Actual result

Write \(n=q^2\) for a square of an odd prime and let \(W_1,W_2\)
be the two positive integral cyclotomic norms of \(L_nF_n\).
For any fixed finite set of primes \(S\) there is a constant
\(c>0\) and infinitely many strict-Q3 degrees \(n=q^2\) with
both packets units at \(S\) and their rational squareclasses
independent. On the *same degrees* there are integers
\(K\ge c\log q\), \(K<q\), with the following properties.

1. No odd prime \(\ell\le K\) divides \(q-1\). Neither
   \(+1\) nor \(-1\bmod q^2\) contains a prime
   \(n<p\le Kn\).
2. If \(n<p\le Kn\) and \(v_p(W_2)\) is odd, its actual
   upper residue degree is **strictly greater than \(K\)**.
   This conclusion applies to any upper odd valuation in the
   window, not to lower-only valuations.
3. Let \(P=p^a\) be the largest power \(\le n\) at a prime
   \(p\le n\). If \(v_p(W_2)\) is odd then
   \[
      p\ge K+3,\qquad P\le n/(K+2).
   \]
   In particular the upper packet has even valuation throughout
   \(n/(K+2)<p\le n\), as well as at primes \(p\le K+2\).
   If both packet valuations are odd, the sharper necessary
   conditions are \(p\ge2K+5\), \(P\le n/(2K+4)\).
   These cuts do not assert the absence of all contacts: even
   valuations can occur.

Consequently a test requiring an upper witness of bounded
odd residue degree in *any fixed multiplicative neighborhood*
of the degree cannot cover all prescribed strict-Q3 prime
squares. This does not preclude a lower-only witness or an
upper witness of larger degree, and does not give a lower
bound on the least full odd-discriminant prime.

## Fixed-degree criterion before choosing a family

An unramified prime \(p\ne q\) contributes to \(v_p(W_i)\)
with a factor of the common residue degree
\(f_i=\operatorname{ord}_{q^i}(p)\) by the ideal norm formula.
Thus an odd valuation forces \(f_i\) odd. For the upper
packet \(f_2=f_1\) or \(q f_1\); the latter cannot give an
actual upper contact for a prime-square degree, by #660
(above the degree also #623). Below the degree this follows
directly from the leading digit argument, with no reliance
on the above-degree result.

In detail let \(p\le q^2\), \(b=\lfloor n/P\rfloor\).
Then \(b<p\le P\) and \(bP\le q^2\), so \(b<q\).
The reduction of \(L_nF_n\) is a nonzero scalar times
\(H_b(X)^P\), where \(H_b(X)=\sum_{j=1}^b X^j/j\).
At \(p=q\), \(H_b=X\), giving units since the critical roots
are nonzero. Otherwise any upper contact forces the
irreducible factor of degree \(f_2\) to divide
\(H_b(X)/X\), of degree \(b-1\). Hence \(f_2<q\),
and moreover \(f_2>1\), because \(p\not\equiv1\bmod q^2\)
for \(p\le q^2\). It follows that \(f_2=f_1>1\).

If both packets are singular at such a prime, a factor
from each packet is required. Their roots have different
orders, so the factors are coprime and have total degree
\(2f_1\). The degree bound is strict at equality: since
\(f_1>1\), \(q\nmid p-1\), and the finite-field norm of
either root is 1 (its order divides a \(q\)-power and
\(p-1\)). The product of their two monic polynomials has
constant 1. If \(b-1=2f_1\), comparison of the constant
term 1 and leading coefficient \(1/b\) of \(H_b(X)/X\)
would force \(b\equiv1\bmod p\), hence \(b=1\), impossible.
Thus \(b\ge2f_1+2\), in agreement with the constant-term
capacity refinement from #560.

For **any prescribed prime \(q\)** one can therefore take
\(\rho\) to be the least odd prime divisor of \(q-1\). If
none exists, there is no odd upper valuation below the
degree. Otherwise below the degree upper odd valuations
require \(b\ge\rho+1\), and shared odd valuations require
\(b\ge2\rho+2\). For instance if \((q-1)/2\) is an odd
prime then no below-degree prime can be odd in both packets:
\(2\rho+2=q+1>b\). This last statement does not invoke
infinitely many safe primes. For the growing family use
\(\rho>K\), yielding the claimed intervals. Above the
degree use the odd order divisor of \(q(q-1)\), the fact
\(q>K\), and exclusion of residue order 1 in the split gap.

## Preserve roughness while covering the split window

Start with the precise **two-row progression** in #739.
With fixed Band-2 auxiliary probes \(r_1,r_2\) it is
\(q\equiv3\bmod A\) where \(A=\operatorname{lcm}(r_1-1,r_2-1)\)
is even and coprime to 3. This specific residue is important:
for every odd \(\ell\mid A\), \(q-1\equiv2\bmod\ell\), so
none of these primes harms roughness. In the fixed-width
bounded-gap log windows for this progression, \(n\) is Q3,
the primes in \(S\) are in Band 1, and the two Band-2 probes
certify the actual independent packet characters.

In the covering from #747 make **only one change**: impose
\(q\equiv -1\bmod\ell\), instead of \(+1\), at every odd
prime \(\ell\le K+1\) not dividing \(A\). This does not
change \(q^2\bmod\ell\), so \(k q^2\pm1\) is composite
for every even \(2\le k\le K\) for which \(k\pm1\) has
such a divisor. These conditions simultaneously forbid
\(\ell\mid q-1\). The remaining \(k\pm1\) are supported on
the fixed primes of \(A\) (including the integer 1).
The exceptional cover in #747 uses a distinct polynomial-size
prime \(>K+1\) for each such case, hence all its residue
conditions are unchanged and introduce no new obstruction
at a small modulus. Odd \(k\) are automatically composite
in the range. The combined progression is reduced and
\(\log M_K=O_A(K)\).

To ensure \(K\gg\log q\) use the same fixed-ratio interval
consequence of the [Thorner–Zaman relative-error PNT,
Theorem 1.1](https://arxiv.org/abs/2108.10878) as #747.
Choose the top of a fixed-ratio rank-certifying window
at log-size \(C K+O(1)\); \(C\) large ensures that \(M_K\)
is below the necessary fixed small power of that endpoint.
A prime in the reduced progression and interval exists.
The exceptional-zero term is included in the lower bound,
as detailed in #747. In particular there is no unproved
Sophie Germain or GRH assumption. The packet rank and the
split/rough restrictions are imposed on the same \(q\).
The packet squareclass product is the full discriminant
squareclass at square degree and is nonsquare on this family.

## Replay and limits

The exact CRT/rank control is \(q=12203587837428419486603\).
Its \(q-1\) factors as \(2\cdot1106629\cdot5513856874087169\),
with recursive Lucas certificates for all large primes.
The first possible odd nontrivial residue degree exceeds one
million, and the exact split-prime cover holds through \(10n\).
At this degree the weighted prime-power ceiling for a shared
odd prime below degree is \(n/2213260\). This fixture does
not assert the existence of a witness inside the excluded
selector's window; it has rank two proved independently.

Run python3 Yamamura/Research/check_rough_residue_gap.py
(Python 3.12, FLINT 0.9, SymPy 1.14). It checks the CRT/rank
fixture, 1609 below-degree leading gcds in a stated small box,
and 5 complete integer resultant parity replays. The sample
has no odd-degree top contacts; this is not evidence that
none can occur outside it. Lean checks rough arithmetic,
the short-digit consequences and CRT fixture arithmetic;
the cyclotomic/local-norm and analytic arguments are written.

The unresolved step is to force an actual full-odd prime at a
prescribed degree. In these examples it is not safe to search
only small residue degrees near the degree, and this
obstruction gives no existence guarantee in the remaining
sectors for arbitrary prescribed \(q\).
