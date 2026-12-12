# A surviving merged angular word need not detect the rational squareclass

Linked exploration: [stationary module angular transfer](../strategies/stationary-module-angular-transfer.md)
and [root issue #1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
This rejects a local strengthening, not Yamamura's conjecture.

**False claim.** At an odd unramified prime, a nonempty odd-depth
profile after the compatible lower-to-upper lift on an actual strict-Q3
odd square, even with a nontrivial coherent cyclotomic-unit probe, forces
a nonsquare rational discriminant in that local field.

**Exact counterexample.** At \(n=3579^2\), \(p=19\), the only two
stationary contacts have orders 3 and 9, roots 7 and 17, and both
depths are one. The full normalized leading unit is \(4\bmod19\),
so the rational discriminant is locally square. The merged parity
polynomial is \((X^{3579}-7)/(X-17)\), of degree 3578. The probe
\(X-8\) has character -1, and the coherent \(U_4\) probe has sign -1
across the two layers, although \(U_2\) has sign +1.

**Mechanism.** Sign against arbitrary probes sees the whole parity
profile, whereas rational valuation sees only its degree modulo two.
The unpaired virtual roots can have even cardinality even though the
actual harmonic polynomial cannot fill any lower fibre. A proof may
still use a global relation forcing an odd-degree profile at a
different prime: here 937 has a unique depth-one contact, and 7
independently gives a nonsquare unit.

Reproduce with
~~~sh
python3 Yamamura/Research/check_stationary_module_angular.py
~~~
