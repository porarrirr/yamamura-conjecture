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
