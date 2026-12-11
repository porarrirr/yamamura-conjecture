# The safe-prime lower odd-order selector is not universal

Candidate: every strict-Q3 prime square n=q² with safe prime q=2r+1 and r
odd admits an odd prime p>n with order r modulo q, giving an odd valuation
in its conductor-q factor (possibly with an order jump modulo q² to
prevent cancellation). This is false even without the odd-valuation
and order-jump requirements.

For n=49, 3481 and 6889, the fixed integer Gaussian Gram diagonal content
of the actual conductor-q vector is 4, so at every such p the factor is
a p-unit. In the first example only two integer entries are needed and
their gcd is Lean-checked. This is an all-prime exclusion, not a bound on
which p were tried. For n=441 the same exclusion holds at its
conductor-7 factor but says nothing about the other conductors of 21.

See [proof and reproducible controls](../strategies/safe-gaussian-projection.md)
and [coordination thread](https://github.com/porarrirr/yamamura-conjecture/issues/1).
The failure does not concern the fully split sector or angular
nonsquareness of a unit. The known split witness at n=49 supports
continuing those routes.
