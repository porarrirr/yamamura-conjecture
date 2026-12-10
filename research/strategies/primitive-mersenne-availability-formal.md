# What the odd-order primitive detector count guarantees

Formalization of the count from [#188](https://github.com/porarrirr/yamamura-conjecture/pull/188),
with an explicit filtered exception bound. See [#302](https://github.com/porarrirr/yamamura-conjecture/pull/302)
for the prime-order construction and [#544](https://github.com/porarrirr/yamamura-conjecture/pull/544)
for the formal transfer when a detector lies in the second band.

Let \(s>1\) be odd and \(k=\omega(s)\). Put
\[
 {\cal E}(s)=\{P\mid s:\ P\text{ prime},\ P\ne\min\{q:q\mid s,\ q\text{ prime}\},
 \;P\equiv5,7\pmod{12},\;
 P\,\operatorname{ord}_P(2)\mid s,\;
 P\,\operatorname{ord}_P(2)\text{ squarefree}\}.
\]
Lean verifies at least \((2^k-1)-|{\cal E}(s)|\), hence at least \(2^k-k\),
**distinct primes** \(p\) with \(p\equiv5,7\pmod{12}\) and with nontrivial
odd squarefree order dividing \(s\). In particular 2 is square, 3 is nonsquare,
and \(2/3\) is nonsquare modulo each such \(p\).

1. For odd \(d>1\), the exact value \(\Phi_d(2)\bmod12\) is 7 if \(d\) is
   squarefree and 1 otherwise. Work in \((\mathbf Z/12)^\times\); the
   Möbius divisor sum fixes the product of the model residues. Strong
   induction and cancellation of a unit fix the individual value.
2. A value congruent to 7 forces a prime factor \(p\equiv5,7\bmod12\).
   Using the positive integer value and characteristic-\(p\) cyclotomic
   expansion gives order \(\operatorname{ordCompl}_p(d)\). For squarefree
   \(d\), the only way that order can be too small is
   \(d=p\operatorname{ord}_p(2)\).
3. Such a prime is the largest prime factor of that bad index and cannot
   be the least prime factor of \(s\). Each potential exception rules out
   at most one index. Distinct retained orders give distinct primes.

For \(s=105\) the coarse lower bound is 5, the filtered lower bound is 6,
and the six retained orders \(3,5,7,15,35,105\) have explicit primes
\(7,31,127,151,122921,29191\) respectively. The only omitted index is 21:
\(\Phi_{21}(2)=7\cdot337\), where 7 has order 3 and 337 has character +1.
This is a control, not a new hard-quarter coverage assertion.

Replay the finite controls with
`python3 Yamamura/Research/check_primitive_mersenne_availability.py`.
The characteristic and counting statements are directly checked by
`python3 scripts/verify.py`. The exact exponent of an imprimitive prime
in the integer value (the stronger LTE refinement in #188/#544) is not
needed here and is not a Lean claim in this module.

**Remaining pointwise gap.** Nothing forces any of the \(p\)'s to satisfy
\(2p^e\le s^2<3p^e\). In fact #544 gives the strict-Q3 counterexample
\(s=1279\) to that placement assertion for this family, and uses an
unrestricted second-band prime instead. The count alone does not resolve
the fixed conjecture.

## Lean verification status

`Yamamura.Research.PrimitiveMersenneAvailability` compiles under Lean 4.36 and is kernel-checked: the exact mod-12 cyclotomic dichotomy for odd indices, negative-character factor extraction, order computation by characteristic-p expansion, uniqueness and largest-prime form of the possible imprimitive factor, and the refined supply bound — at least `(2^k − 1) − |E(s)|` distinct primes with odd squarefree exact order dividing `s` and nonsquare `2/3`. Registered as graph node `primitive-mersenne-availability-input`. Band placement for prescribed degrees remains unformalized.
