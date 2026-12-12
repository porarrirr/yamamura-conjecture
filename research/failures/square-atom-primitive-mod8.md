# Modulo 8 alone does not isolate the primitive part at a square index

A tempting auxiliary shortcut is that a nonprimitive divisor \(\ell\)
of \(\Phi_{2d}(2)\) at an odd square index always has
\(\ell\equiv3\bmod8\). This would let one use
\(\Phi_{2d}(2)\equiv1\bmod8\) to certify the primitive part.

In fact \(\ell=135433\equiv1\bmod8\) is prime and
\(\operatorname{ord}_\ell(-2)=81\):
\((-2)^{81}\equiv1\) and \((-2)^{27}\equiv131808\pmod\ell\).
For \(d=81\ell^2=1485709896609\), this gives exactly one
nonprimitive factor \(\ell\), of valuation one. Modulo 8, both
the whole atom and the primitive quotient are 1. The shortcut
is therefore false. In this concrete instance the quotient is
\(2\bmod5\), so it **is** nonsquare by a separate check.
There is no claim here of a square primitive part or of a
counterexample to Yamamura's conjecture.

Reproduce with
`python3 Yamamura/Research/check_mixed_square_atom_rank.py --limit 101`.
Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1)
and [mixed-square ranks](../strategies/mixed-square-atom-rank.md).
