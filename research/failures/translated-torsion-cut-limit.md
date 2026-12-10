# An actual proper Möbius cross edge can cancel at an above-degree prime

Ref [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1) and the [translated torsion strategy](../strategies/translated-torsion-cut.md).

**Rejected auxiliary extension.** At every odd degree and every prime above it, two actual stationary roots related by a nonreciprocal finite-log Möbius transformation cannot contribute a cancelling pair of valuation-one terms.

**Exact counterexample.** Take $n=459$, $p=919$ (prime). The split stationary roots are exactly 462 and 612, and $612=(1-462)^{-1}\bmod919$ is neither 462 nor its inverse. They have distinct conductors 459 and 153. Their unique lifts modulo $919^2$ are 844104 and 759706. The critical values of $1+\sum_{j=1}^{459}X^j/j$ are respectively $919\cdot535$ and $919\cdot413$ modulo $919^2$. Since $919>459$ and every 459th root splits, the two parity rows each contribute odd valuation and cancel in the full valuation (exactly two). This occurs in the split Frobenius identity case, outside the exact and growing-gap exclusions; the degree is not an odd square.

**Two weaker shortcuts also fail.** Different conductors need not be in different finite-log orbits: the constructive field example in the strategy has orders 57 and 171 at $p=37$. Only unequal Frobenius orbit lengths rule out an edge. Also, treating $x=1/2$ as a proper translated pair gives false candidates. For example at $g=8$, $p=127$, $n=119$, $x=64$ satisfies $x^n=1$ and $1-x=x$. The center terms of the same-orientation tail differences vanish identically there. Factoring $2X-1$ before the resultant removes that spurious obstruction; there is no claim about valuation from this self pair.

Replay: python3 Yamamura/Research/check_translated_torsion_cut.py; python3 scripts/verify.py. The first case disproves only the stated auxiliary extension, not Yamamura.
