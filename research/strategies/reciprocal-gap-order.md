# The short reciprocal trace is constrained by the degree's own torsion

Refs #1, #433, #616, #623, #652, #653, #655. Mathematical research;
no selected route or final-endpoint claim.

## 1. An order cut applying pointwise to the actual reciprocal pairs

Let n>1 be odd, p>n prime, g=p−n=2h, and let x be a nonidentity
n-th root of unity of exact order d in an algebraic closure of F_p.
Write F_n(X)=1+Σ_{i=1}^n X^i/i in characteristic p. Set t=x+x⁻¹,
and let T_0=2, T_1=Y, T_{k+1}=Y T_k−T_{k−1}. Thus T_k(t)=x^k+x^−k,
and T_k is monic of degree k for k≥1.

The finite logarithm L_p(X)=Σ_{i=1}^{p−1} X^i/i satisfies
L_p(x⁻¹)=−x^−p L_p(x), by i↦p−i. In x^−h F_n(x)+x^h F_n(x⁻¹),
the two L_p terms therefore cancel since x^p=x^g. The missing terms
i=p−j, 1≤j≤2h−1, contribute
(x^(h−j)+x^(j−h))/j. Thus the symmetric sum is E_h(t), where

    E_h(Y) = T_h(Y) + 2/h
             + Σ_{k=1}^{h−1} [1/(h−k)+1/(h+k)] T_k(Y).

This is the short-even-part identity of #653 and agrees with the
reciprocal reduction of #616. The derivation on the torsion group
also works for g≥n: no claim is made that a representative modulo
X^n−1 has degree h in that case; E_h itself is monic of degree h.

The new cut uses the actual finite-field arithmetic of this trace:
Frobenius powers act on x as x↦x^(p^i)=x^(g^i). For nonzero x,y,
x+x⁻¹=y+y⁻¹ iff y=x or y=x⁻¹, by multiplying through to get
(x−y)(xy−1)=0. Hence the exact trace orbit length is

    m_d = min { k≥1 : g^k ≡ ±1 (mod d) }.

If both F_n(x) and F_n(x⁻¹) vanish, all m_d distinct Frobenius
translates of t are roots of E_h, and consequently

    m_d ≤ h,        d | (g^m_d − 1) or d | (g^m_d + 1),
    d ≤ g^h+1.                                           (1)

If inversion is already in the Frobenius orbit of x, one vanishing
is enough: its inverse vanishes by Frobenius. If several conductors
each have an actual reciprocal pair, then the sum of their m_d is
at most h: distinct conductors give disjoint trace orbits because
equality of traces preserves exact order. The same budget counts
several distinct active trace orbits within one conductor.

For d=q^j, q odd prime, use f=ord_d(g). If f is prime to q,
reduction modulo q has the same order, since the reduction kernel
of the unit group has q-power size. Among the cyclotomic factors
of g^f−1 only Φ_f(g) can then be divisible by q: otherwise the
reduced order would divide a proper divisor of f. Thus
q^j | Φ_f(g), with Φ_f(g) bounded in magnitude by (g+1)^φ(f).
This optional filter requires q∤f; (1) does not.

## 2. Growing exclusions on prime-power degrees

At n=q² any reciprocal collision must satisfy q≤g^h+1, so

    p ≤ (g^(g/2)+1)^2 + g.

In particular log p=O(g log g) in this family, improving the
all-odd-degree O(g^5) bound on log p of #616 for this case.
For the primitive conductor q² alone the tighter necessary
condition is p≤g^h+1+g. Thus every even gap within
c log(q)/log(log(q)) for any fixed c<2 (c<4 for the upper
conductor alone), at sufficiently large q, excludes actual
reciprocal cancellation. These asymptotic claims follow from
(g/2) log g = (c/2+o(1)) log q at the interval endpoint and
monotonicity on g≥2. At n=q^(2a) the same conductor-specific
cut q^j≤g^h+1 applies, with no assumption on a.

For a fixed even g an exact arithmetic overlist for q is the
prime divisors of Π_{k=1}^h (g^(2k)−1), followed by p=q²+g
primality and the exact order check. This integer is nonzero
and has O(g² log g) bits; no factoring claim is needed.

## 3. A linear-width cut for safe prime roots

Let q=2r+1 with r an odd prime, and let 0<g<q−1. Since g is
even, g modulo q is neither 0 nor ±1. Its order modulo q is
therefore r or 2r. Every trace return modulo q or q² has
length at least r: a signed return at k gives a return at
2k modulo q, so r|k. But h=g/2<r. Hence no reciprocal
singular pair in either actual conductor anywhere in this
interval, independent of the two-adic quartile or prime
distribution.

In particular, when ord_q(p) is even, both conductor norms
are p-units. The order of p modulo q² differs from the order
modulo q by at most the odd factor q, so it too is even;
inversion belongs to each such orbit because modulo an odd
prime power the unique element of order two is −1.
More generally if q is safe and g mod q is neither 0 nor
±1, simultaneous support involving an actual reciprocal
pair in both conductors needs h≥2r. For even order this is
an unconditional common-support exclusion for g<2(q−1)
with these congruence exclusions. For odd order it concerns
only reciprocal pairs, not arbitrary common support.

For the odd-order branch in the linear-width interval,
#655 gives at most one contributing lower orbit, and an
order jump excludes upper support by #623. A lower root of
odd depth then gives odd full discriminant valuation. None
of these steps proves the existence of such a prime or of
such a lower root. Even-order units need not be square.
An odd-order nonreciprocal pair can cancel: n=25,p=31 has
two different singular roots in the lower conductor (#653),
not reciprocal to each other. The actual n=21,p=41
reciprocal collision from #616 lies outside the new small-gap
exclusion and is retained by (1).

## Replay and first open obligation

    python3 Yamamura/Research/check_reciprocal_gap_order.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The Python check uses two independent constructions of the
symmetric part in F_p[X]/(X^n−1), direct cyclotomic gcds,
and signed orbit orders. Lean checks the trace fibre
identity, order divisor from the Frobenius return, degree
budget, size bound and safe-prime arithmetic. The finite-log
reindexing, field-orbit application and norm linkage are the
written proof above.

First unresolved obligation: find a degree-adapted prime
with an actual nonsquare unit or a surviving odd valuation
for every prescribed Q3 prime square. In particular do not
assume a prime exists in the linear-width interval, that one
has odd residue degree, or that a permitted orbit actually
contributes.
