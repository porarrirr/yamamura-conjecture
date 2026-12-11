# Root-edge support is not a uniform prime selector

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#596](https://github.com/porarrirr/yamamura-conjecture/pull/596),
[the fixed-offset theorem](../strategies/root-edge-dynamics.md).

The assertion “if \(p=s+2\) is prime and all reciprocal collisions
are excluded, then the discriminant is nonsquare at \(p\)” is
false. In the actual strict-Q3 odd-square degrees \(29^2,461^2\),
the full normalized products are \(14\bmod31\) and \(8\bmod463\),
respectively, both nonzero squares. At these two degrees \(s\)
is prime and \(2\) has even order modulo \(s\); the theorem in fact
excludes *every* leading zero here. The failure is angular and
does not result from higher lifting depth or cancellation of
two stationary factors. By contrast the same offset yields
nonsquare units for \(5^2,59^2,165^2,227^2\), so no single sign
can be assigned from this support pattern.

The hypothesis \(p=s+c\) prime for fixed \(c\) cannot be assumed
for an arbitrary prescribed \(s\). A finite list of fixed offsets
also does not provide such a guarantee: for distinct odd primes
\(\ell_c\) one can impose \(s\equiv-c\bmod\ell_c\) and \(s\) odd,
so each \(s+c\) is composite for all sufficiently large members
of that progression. The same progression has strict-Q3 odd
squares in all sufficiently large Q3 windows. This obstruction
does not rule out varying offsets, other bands or a global
squareclass proof.

There is a simple asymmetry on the other side of the root. If
\(p\le s<\sqrt 2\,p\), then \(N=s^2\in[p^2,2p^2)\) and
\(p^2F_N\) reduces to the monomial \(X^{p^2}\) modulo \(p\).
Its product over all nonidentity \(N\)-th roots is \(1\bmod p\)
by the integral resultant, even when \(s=p\). Thus its normalized
critical product is a square unit. The remaining factor \(N\) and
the overall normalization are squares and the sign is positive at
odd-square \(N\). This entire one-sided band cannot supply a
nonsquare local witness at an odd prime \(p\).

Exact controls: `python3 Yamamura/Research/check_root_edge_dynamics.py`.
