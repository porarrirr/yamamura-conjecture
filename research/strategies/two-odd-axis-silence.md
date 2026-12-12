# Conditional 27-branch obstruction for 953²

Mathematical supplement to the actual one-axis 113² cap, extending
[#731](https://github.com/porarrirr/yamamura-conjecture/pull/731) and
[#733](https://github.com/porarrirr/yamamura-conjecture/pull/733).
This is a statement about the primitive parity projection, not a
claim that the actual 953² upper array is line-free.

Let the real cyclic group have order (M=2^t m), where the odd
part m has exactly two distinct prime divisors (ale b). Retain
the entire binary primary filtration, i.e. project modulo
(Phi_m(T)^{2^t}) over (mathbb F_2). The primitive-silent
space is the sum of the period (M/a) and (M/b) spaces.
Indeed a period-(M/a) word is a multiple of
((T^M-1)/(T^{M/a}-1)); this is divisible by
(Phi_m(T)^{2^t}). The other period is analogous. Their
intersection has period (M/(ab)), so the sum has exactly the
kernel dimension (M-2^tarphi(m)).

On each coset of the order-(ab) subgroup, CRT identifies
the two period directions with an (a)-by-(b) array
(f(i,j)=u_i+v_j) in (mathbb F_2). Say an array is line-free
if it contains no entire all-one row or column. If a line-free
array is nonzero, both margins are nonconstant: a constant
margin would force a complete one-line in the other direction.
For weights (r,s) of the margins the array weight is exactly
(r(b-s)+(a-r)s), and its parity is (r+smod2).

Suppose its weight is odd. Reflect the two margins if necessary
so that (2rle a); reflection preserves the weight and parity.
If (r=1), parity requires (sge2), giving weight at least
(2a+b-4). If (rge2), then
[
 w=a+r(b-2)+(s-1)(a-2r) ge a+2(b-2) ge 2a+b-4.
]
This bound is attained by (r=1,s=2). If the total word has odd
weight and every coset is line-free, at least one coset has odd
weight, so the same bound holds for the total. Lean checks the
integer bound and its order-seven/order-seventeen specialization.

For (q=953) the real group order is (476=4cdot7cdot17).
Consequently a sole shared-odd companion from #731 would need
**at least 27 odd upper real branches** *if* no full order-seven
or order-seventeen coset occurs in its actual parity word. A
hypothetical weight-27 example is an abstract one-row/two-column
sum; it is not an actual harmonic contact. The actual q113 method
excludes full cosets at that different degree using trace and
conjugate-cell caps. Establishing suitable actual line caps at
953² (or, instead, a stronger universal selector) remains open.

## Actual line-free applications at 59² and 83²

The prerequisite of this weight bound can already be certified
for fine upper words at these two different safe-prime degrees.
Let (q=59) or (83), (q-1=2ell), and use the imaginary
quadratic subfield of the full q² cyclotomic field. The exact
upper quadratic content is 1 by the upper-content certificate
in [#674](https://github.com/porarrirr/yamamura-conjecture/pull/674)
at 59² and [#729](https://github.com/porarrirr/yamamura-conjecture/pull/729)
at 83². At a split rational prime the two components of the norm
cannot both vanish: evaluating the integral quadratic coordinates
at the two distinct roots would make both coefficients divisible
by p. Thus the fine real contacts all lift into a **single**
complex orientation at each p. All upper primes split completely
in both cases by those same certificates.

The full-q² tame trace moment ideal of #674 has index 1 away from
q for each of these two actual polynomials. A full real
order-(ell) line would lift, by the common orientation, to a
full complex tame orbit of positive-depth roots. Both trace
moments would vanish at its relative place, contradicting the
unit ideal. A full real order-q line would instead give a full
complex wild fibre; this is excluded by the Cauchy numerator
argument in the [full-lift note](q113-full-lift-silence.md).
Here all upper supporting p are larger than q² because they
split fully. Hence each actual fine word is line-free on both
axes, regardless of its parity.

It follows that an **odd rational upper valuation** whose fine
primitive component is zero requires at least **113** odd real
branches at 59² and at least **161** at 83². These are actual
arithmetic prerequisites followed by a conditional alternative:
we do not assert that such a silent prime exists or that fine
silence is excluded at either of these degrees. In contrast,
the additional empty-column property in the 113² calculation
rules it out entirely. The dependencies are the immutable
[#674 source](https://github.com/porarrirr/yamamura-conjecture/tree/5f082b8eb5022dcbf618ec52028458c8aea58100)
and [#729 source](https://github.com/porarrirr/yamamura-conjecture/tree/4f06b7ca4b9bfb6520b680907b582f58e1097416);
their large arithmetic is used, not rerun here.
