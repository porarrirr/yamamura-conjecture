# Near-root Frobenius shape alone does not determine the actual sign

The pointwise large simple, nonrational core in
[the near-root strategy](../strategies/near-root-reciprocal-tail.md)
is a reduction of [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
Two proposed short conclusions do not hold.

1. **“One of the first three primes above the square root gives a
   negative unit.”** At the strict-Q3 degree \(n=41^2=1681\), the first
   three are \(43,47,53\). The forward normalized resultant units
   \(\prod_{\alpha:K_b(\alpha)=0}S_n(\alpha)\), including all root
   multiplicities, are respectively \(17,9,47\). They are all nonzero
   squares in their prime fields. This does not assert that the
   discriminant is square (other primes do certify nonsquareness).
2. **“Primitive \(h\bmod s\) and an entirely simple nonrational band
   outside the five Möbius packets suffice.”** At \((s,p)=(41,47)\)
   and \((59,67)\), \(h=p-s\) is primitive modulo prime \(s\).
   Both harmonic bands are squarefree, have no prime-field roots,
   and have no roots with \(a^p=T(a)\) in any of the five short
   nonidentity Möbius packets. But the full units are respectively
   \(9\bmod47\) (positive) and \(66\bmod67\) (negative). Primitivity
   ensures nonzero, not either sign. This defeats inferring a pointwise
   sign from absence of the explicitly bounded exceptions.

Reproduce with
`python3 Yamamura/Research/check_near_root_reciprocal_tail.py --bound 100`.
The check compares independent forward and reciprocal polynomial
norms; it does not model the remaining sign as random.
