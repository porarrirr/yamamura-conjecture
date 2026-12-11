# The raw primitive budget cannot count through the next power shell

Refs #1 (target, exploration), #576, and [band-adaptive surviving primes](../strategies/polynomial-sector-witness.md).

In the same strict Q3 block \(n\in(\alpha X,\beta X)\), \(\alpha=3/2\),
\(\beta=7/4\), consider a budget that includes every \(\Phi_h(p)\)
with odd \(h\) up to the largest leading harmonic degree in the block,
for each sector prime \(p\). Divisibility by this budget is a necessary
condition for a small odd row, not sufficient.

If the cutoff passes \(cX^{1/5}\) for a fixed \(c>\beta^{1/5}\),
take a closed subinterval of positive length in
\((\beta^{1/5},c)\) and restrict \(p/X^{1/5}\) to this subinterval.
For all large \(X\), \(p^4<n<p^5\) **throughout** the block, so
\(u=4\) and \(b=\lfloor n/p^4\rfloor\gg p\). The budget includes
all odd indices up to a fixed positive multiple of \(p\) in this
interval. As \(\Phi_h(p)\ge (p-1)^{\varphi(h)}\) and the odd
totient sum is asymptotic to \(2z^2/\pi^2\), its logarithm is
\(\gg \sum p^2\log p\gg X^{3/5}\) by the fixed-modulus PNT in the
sector. Even after charging exact primitive factors, that is larger
than the total prime-root logarithmic mass \(O(\sqrt X)\).

Thus this *unfiltered logarithmic budget* is too big to give a useful
exception count past this shell. This does not prove the exceptional
set is large: most budget primes may be small, irrelevant, or absent
from the actual harmonic resultant. Next: filter primitive factors by
the actual harmonic gcd, or bound their prime divisors near \(\sqrt X\)
rather than charging all logarithmic mass. No obstruction to
nonsquareness itself is shown.
