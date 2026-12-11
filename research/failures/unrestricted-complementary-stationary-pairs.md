# A reflected stationary pair can occur and its two depths can differ

For [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
The unrestricted auxiliary claim “if $N$ is a strict-Q3 odd square
and $p\nmid N$, then two stationary residues cannot sum to one” is
false. It is also false that simultaneous stationary residues summing
to one must have equal normalized $p$-adic valuation.

Take $N=115^2=13225$ and $p=11$. The stationary gcd in
$\mathbf F_{11}[X]$ is $(X-3)(X-9)$. These are nonidentity
order-five roots, sum to one, and are not reciprocal. The two values
of $11^3 F_N$ at their Teichmüller lifts are 1023 and 242 modulo
$11^3$, of valuations 1 and 2. All other critical values are units
after the same normalization. Thus the full discriminant valuation
is odd; this is not a counterexample to the conjecture.

Reproduce with Python 3.12.16, SymPy 1.14.0 and python-flint 0.9.0:

    python3 Yamamura/Research/check_complementary_root_edge.py

See [the proof and precise range](../strategies/complementary-root-edge.md):
at $N=(p-c)^2$, $p>c^2,\ c=2,4,6$, the reflected pair is
excluded in every residue degree. The failure here is well outside
that range and does not test reciprocal pairs.
