# Scalar congruences cannot select an inert R3 prime outside the split sector

Refs #1, #537, #553 and #555. This is a limitation of a proposed
proof strategy, not a counterexample to Yamamura's conjecture.
It does not assert that either possible support actually occurs
in the pinned harmonic norm.

## Exact obstruction

Let \(M>0\) be any fixed modulus, and let \(L=\operatorname{lcm}(M,1701)\),
where \(1701=7\cdot243\). Write \(L=3^v E\) with \(\gcd(3,E)=1\);
then \(v\ge5\) and \(7\mid E\). Fix any unit \(a\) modulo \(L\)
satisfying \(a\equiv1\bmod 3\) and \((a/7)=-1\), and any cutoff
\(T\). There exist positive squarefree integers \(V_0,V_1\), each
a product of two distinct primes exceeding \(T\), with:

1. \(V_0\equiv V_1\equiv a\bmod L\) (in particular modulo \(M\));
2. all four prime factors split at 3, and each product has exactly
   one 7-nonresidue factor;
3. the nonresidue factor of \(V_0\) is \(1\bmod243\), whereas
   the nonresidue factor of \(V_1\) is \(4\bmod243\).

**Proof.** In \((\mathbb Z/3^v)^\times\times(\mathbb Z/E)^\times\),
choose \(b_i=(c_i,a\bmod E)\), where \(c_0=1,c_1=4\).
Let \(b_i\) also denote the corresponding CRT unit modulo \(L\).
The unit \(b_i^{-1}a\) has second coordinate 1. Since \(a,c_i\)
are 1 modulo 3, its first coordinate is also 1 modulo 3.
By Dirichlet's theorem choose primes \(p_i\equiv b_i\bmod L\)
and \(q_i\equiv b_i^{-1}a\bmod L\), sequentially above the cutoff
and all distinct. Then \(V_i=p_iq_i\) has residue \(a\).
The \(p_i\) have exactly the specified 243 classes and the
nonresidue class \(a\bmod7\), and \(q_i\equiv1\bmod7\).
Each prime occurs once, proving the three properties.

This also applies to a finite list of congruence checks by taking
the least common multiple of their moduli. The unit hypothesis
matters: if a tested modulus already shares a known factor with
\(U\), that is genuine additional prime-support evidence. For
unit observations, knowing \(U\bmod M\) and the 7-symbol cannot
alone force an escaping factor. A proof about the actual \(U\)
must use more: its fold, an independently located divisor, or
information about the individual cyclotomic ideals before taking
the rational norm. This does not rule out any of those approaches.

## Explicit check above twenty billion

For \(M=L=1701\) and \(a=1459\), the following distinct primes
realize the two cases:

| \(p_i\) | \(q_i\) | \(p_i \bmod 243\) | \(p_i \bmod7\) | \(q_i \bmod7\) | \(p_iq_i\bmod1701\) |
|---:|---:|---:|---:|---:|---:|
| 20000026063 | 20000034811 | 1 | 3 | 1 | 1459 |
| 20000044291 | 20000052367 | 4 | 3 | 1 | 1459 |

```python
from math import isqrt
for p, q, r in [(20000026063, 20000034811, 1), (20000044291, 20000052367, 4)]:
    for x in (p, q):
        assert x > 20_000_000_000
        assert all(x % k for k in range(2, isqrt(x) + 1))
        assert x % 3 == 1
    assert p != q and (p % 243, p % 7, q % 7) == (r, 3, 1)
    assert p*q % 1701 == 1459
```

## Lean scope

`Yamamura/Research/PrimeSectorAliasing.lean` invokes Mathlib's
formal Dirichlet theorem to construct distinct prime pairs in
prescribed unit classes, and uses the CRT ring equivalence to
fix the second prime's second coordinate to 1. `opposite_243_sectors` verifies the common scalar residue and the
first-prime 243 and matching 7 projections, with both second primes
1 modulo 7. The split-at-3 observation above additionally uses
the displayed premise on the scalar class. The explicit prime
example was checked by exact trial division.

This result does not depend on the unfinished conductor-243
norm calculation and does not add any final proof dependency.

## Lean verification status

`Yamamura.Research.PrimeSectorAliasing` compiles under Lean 4.36 and is kernel-checked: using Mathlib formal Dirichlet and CRT theorems, two squarefree products of distinct larger primes share any fixed unit scalar residue while differing in the 243-split coordinate, each with exactly one 7-nonresidue prime. Registered as graph node `prime-sector-aliasing-input`. Use of actual cyclotomic-ideal data or exact support, rather than scalar residues alone, remains unformalized.
