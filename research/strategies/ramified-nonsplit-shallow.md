# Shallow ramified transfer without full splitting

The Lean 4.36 modules formalize the shallow part of the transfer in #40
for the unscaled degree-m harmonic seed (and r≥2). They lift the
full-splitting restriction of #343. They do not claim the deeper
Taylor coefficient or all-depth singular results of #45/#105/#292.

Let p be an odd prime not dividing m, q=p^r, N=mq with N≡1 mod 4,
and H_m(X)=∑_{j=1}^m X^j/j. Require that H_m(1) is a p-adic unit and
that v_p(H_m(w))<2 at every nonidentity m-th root w in a p-adic
algebraic closure. Then the actual rational discriminant, interpreted
over Q_p, is a nonzero square times

    m * p^(-r(N-2)) * resultant(1+X+⋯+X^(m-1), H_m).

This is a statement about the whole square class in Q_p, not just a
valuation or an extension-field witness. In particular, for m<p one
can replace the rootwise shallow condition by the sufficient condition
that the degree-m seed resultant has valuation at most 1. Each harmonic
evaluation is integral in this case, so its norm is at least the norm
of the product. No factoring into unramified orbits is needed.

## Proof mechanism and scope

Separate the coefficients by p-unit and p-divisible indices. At the
first p-unit layer, for z in a ramified orbit, put w=z^p. For a residue
b with p∤b the sum over j of z^(b+pj)/b is zero if w is a nonidentity
m-th root: the geometric sum in w is zero exactly. Replacing 1/b by
1/(b+pj) changes each term by a multiple of p with p-integral
denominator. The leading p eliminates that difference modulo p²;
higher layers and the constant term already carry p². No Teichmüller
lift or assumption m|p−1 appears anywhere in this argument. In the
identity fiber the comparison is modulo p instead.

Lean enumerates the critical roots using a primitive m-th root
times a primitive q-th root. Taking q-th powers permutes the m-th
roots, so the harmonic reference product is H_m(1)^(q−1) times the
q-th power of the rational seed resultant. The strict relative
perturbation inequality descends to Q_p. Hensel at 1 makes the quotient
a square there, and an exact Sylvester identity links it to the
unmodified target's discriminant.

## Reproducible nonsplit control

For (m,p)=(9,11) the exact degree-9 seed resultant is
306236856729921117043081411 / 1626313721561225625600000000,
with residue 10 modulo 11. Also H_9(1)=7129/2520 has residue 1,
and 9 times the resultant still has residue 10, a nonsquare. The
order of 11 modulo 9 is 6, so primitive ninth roots do not split
over Q_11. The proved criterion therefore applies on paper to all
degrees 9·11^(2k), k≥1; k=5 gives hard-quarter degree
233436821409=483153², beyond #250's finite root prefix. This does
not assert novelty relative to every paper-only family.

The arithmetic check below repeats the rational calculation via
independent Bareiss and Euclidean algorithms. It does not compute
the huge discriminant, and does not itself constitute a Lean proof
of the numerical seed specialization.

~~~sh
python3 Yamamura/Research/check_nonsplit_shallow_seed9.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
lake env leanchecker --verbose Yamamura.Research.RamifiedShallowPrecision
lake env leanchecker --verbose Yamamura.Research.RamifiedShallowSquareClass
~~~

The general problem is unchanged: in particular prime-square
degrees have m=1 at their unique ramified prime, so their even
inflation cannot be settled by this residue criterion there.
The immediate follow-ups are kernel-checking the finite arithmetic
specialization and carrying the identity comparison one digit
further when H_m(1) is itself singular.
