# Explicit lower depth and independent above-degree probes at 233²

Refs [#1 scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7648702027),
[#723](https://github.com/porarrirr/yamamura-conjecture/pull/723),
[#736](https://github.com/porarrirr/yamamura-conjecture/pull/736).
Pointwise experiment on the actual strict-Q3 degree \(n=233^2=54289\),
not a family obtained by choosing a prime in the degree.

## Result and noncancellation

There are at least two distinct primes at which the rational
discriminant has odd valuation: the explicit 467 below the
degree and at least one above the degree. At least two distinct
primes above the degree have odd valuation in at least one of the
two cyclotomic norms. The two upper witnesses in the latter
count are independent packet rows; they need not both have
odd valuation in the full product.

Let \(W_1,W_2\) be the positive stationary norms of
\(A_n=L_n(1+\sum_{j=1}^n X^j/j)\) at \(\Phi_{233},\Phi_{233^2}\).
Their product is the rational discriminant squareclass at
this odd-square degree. The normalized digit at
\(p=467\) (the largest \(p\)-power \(\le n\) is \(p\)) is
\(H_{116}=\sum_{j=1}^{116}X^j/j\). The gcd with \(X^n-1\)
is exactly \(X-256\) modulo 467. The root has order 233, so
the other packet is a unit. Its Teichmüller lift modulo
\(467^2\) is 5393. The normalized value is \(467F_n(5393)\equiv26\cdot467\pmod{467^2}\). Therefore
the valuation of \(W_1\) is exactly one. The computation
independently checks ascending powers and descending Horner
evaluation of the normalized polynomial.

## Full above-degree character rows

The two composite probe moduli are
\(N_r=\Phi_{233}(r)\) for \(r=6,8\). The rational Jacobi signs
of \((W_1,W_2)\) are, respectively, \((-1,+1),(+1,-1)\).
For \(r=6\), all harmonic denominators are invertible
modulo \(N_6\); for \(r=8\) the only nonunit denominator prime
is \(1399\), once in \(N_8\), and the local normalization is
\(1399F_n\). The CRT-normalized \(A\) differs from the integral
\(A_n\) by a CRT unit. Both packet degrees are even so its
effect on each Jacobi sign is trivial. The calculation checks
that both norms are units modulo each \(N_r\).

For the deterministic aggregate, use the same cyclic norm
and independent binomial replay as #736: reduce modulo
\(X^n-1\), form the product of the \(q=233\) substitutions
\(X\mapsto X^{1+qk}\) by a doubling recurrence, and express
the result at primitive \(q^2\)-th roots in \(X^q\).
At the order-\(q\) roots, just sum coefficients over
congruent exponents modulo \(q\). Evaluating the two
rows over the complete set \(r^i,\ 1\le i<q\), modulo \(N_r\)
gives the two packet resultants, since all \(r^i\) are
distinct modulo every underlying prime (each such prime has
\(r\) of exact order \(q\)). The upper norm at \(r\) is also
replayed directly in \((\mathbb Z/N_r\mathbb Z)[X]/(X^q-r)\).

These are **above-degree** parity rows, not merely arbitrary
quadratic characters. For all primes \(p\le n/2\) with
\((p/N_r)=-1\) other than \(2,q\), strip the dominant
\(p\)-power from \(F_n\), compute the actual leading
harmonic digit \(H_b\), and check its gcd against \(X^n-1\)
after removing the noncritical root 1. No such contact has
odd residue degree in the 1,434/1,503 analyzed cases.
An unramified local norm term from a place with even
residue degree has even valuation; at primes with no
contact there is zero valuation. Band 1 makes the
remaining \(p\le n\) (including \(2,q\)) units. Thus
the two Jacobi sign rows give independent sums of true
above-degree packet parity vectors. Their span has
dimension two and each row gives a nonzero full parity,
so at least one above-degree prime has odd discriminant
valuation. It is distinct from the explicit prime 467.

Unlike the method at 953², the two measured rows here do not
by themselves distinguish two high full-odd primes. One
upper packet row of type \((0,1)\) and one of type \((1,1)\)
can realize the two sums with only one full-odd prime above
the degree. We make no claim that the high witness is fully
split or has valuation exactly one.

## Replay and open point

Run python3 Yamamura/Research/check_q233_two_sided_support.py
using Python 3.12, python-flint 0.9.0 and SymPy 1.14.0.
It checks the explicit depth, CRT scalings, independent
binomial evaluations, and both exact signed screens. The
Lean module checks primality and anchor arithmetic, not
the large polynomials and local-norm interpretation.
The remaining pointwise obstruction is to select actual
noncancelling rows without fitting the auxiliary probes
individually for each prescribed degree.
