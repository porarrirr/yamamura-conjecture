# Quadratic content alone does not determine the split Hasse ratio

Exploration node `target`; refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#476](https://github.com/porarrirr/yamamura-conjecture/pull/476),
[#664](https://github.com/porarrirr/yamamura-conjecture/pull/664),
[#788](https://github.com/porarrirr/yamamura-conjecture/pull/788).

## Rejected auxiliary claim

Let `n=q^(2e)`, with `q` prime and `q=3 mod 4`, and let `c` be the
integral content of the complete critical norm in `Q(sqrt(-q))`.
The tempting extension of the inert formula is:

> At every odd split prime `p != q` where the full discriminant is locally
> square, the ratio of the two harmonic trace-form Hasse signs is
> `chi_p(-1)^v_p(c)`.

This claim is false for the actual polynomial with constant coefficient one.
PR #788 does not assert it: the purpose of this note is to prevent that
extension from being used as the next step of a purported complete proof.

## Exact counterexample and comparison

At `n=121607^2` and `p=729643`, the complete stationary contact gcd is the
product of the two linear factors with roots `596920` and `584262`.
They lie in opposite quadratic branches and have respective depths `(1,1)`.
The normalized divided digits of `p F_n` are `265461` and `489549`.
The full normalized norm unit is `398078`, a quadratic residue modulo `p`.
Thus the full discriminant is square over `Q_p`, `v_p(c)=1`, and
`chi_p(-1)=-1`. Nevertheless the exact Hasse ratio is `+1`, not `-1`.

The omitted factor is the character on the inverse pairs with unequal
depth parity. Choosing representatives consistently from the positive
quadratic branch, that factor is `-1` in this example. In the comparison
`n=7307^2`, `p=102299`, the same content depth `1` and the same
`chi_p(-1)=-1` occur, but the omitted factor is `+1` and the Hasse ratio
is `-1`.

These degrees and their contacts were already present in #664. This work
independently recomputes them to distinguish the content from the missing
inverse-pair information; it does not claim new degree coverage. Both
degrees have an independent nonsquare unit at `p=11`, so neither is a
rational-square discriminant or a counterexample to Yamamura's conjecture.

## Why combining existing signs does not give a contradiction

The [split-content reduction](../strategies/split-content-mismatch.md)
proves that, under the rational-square hypothesis, the complete tame odd
ratio is `(q/c) E`, where `E` is the product of the split mismatch factors.
For strict Q3, the prior content theorem #476 already forces `(q/c)=-1`,
and the prior global marker equation #689 forces the ratio to be `-1`.
The resulting condition is `E=+1`. It is compatible with the square
hypothesis; a contradiction requires an additional theorem about the
actual harmonic mismatch factors.

## Reproduction and scope

```sh
python3 Yamamura/Research/check_split_content_mismatch.py
python3 Yamamura/Research/check_split_digits_independent.py
lake env lean Yamamura/Research/SplitContentMismatch.lean
python3 scripts/verify.py
```

The Python replay requires `python-flint==0.9.0` and uses exact modular
polynomials, integer modular powers and complete stationary gcds. It
does not factor the very large integer norm. The Lean module proves the
field-norm inversion identity and the arbitrary-depth finite product
formula. The cyclotomic/local-field interpretation and the large-input
computations are not kernel certificates. The failed claim is local
content sufficiency, not the conjecture or the inert-sector theorem.
