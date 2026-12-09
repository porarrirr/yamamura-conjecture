# Uniformly bounded local prime witnesses are impossible

Refs #1 and draft #2. Exact refuted auxiliary claim: there is a fixed
finite set S of primes such that, for every n>1 with n=1 mod 4,
disc(F_n) is a nonsquare in at least one Q_p, p in S.

The construction and proof are in
[dyadic-squareclass.md](../strategies/dyadic-squareclass.md).
For every finite S, infinitely many odd square degrees n have
disc(F_n) a square in all Q_p for p in S. In particular, when
S={2,3,5}, n=233869927201 is one constructed degree; the local
square conclusion follows from the proof, not a full computation
of its discriminant.

Reproduce integer congruences and the small independent determinant
checks with Python 3.13.5:
```sh
python3 Yamamura/Research/dyadic_squareclass_check.py 257
```

This is not a counterexample to the target: a prime outside S can
still witness nonsquareness. A bound depending on n or a genuinely
global proof remains possible. The abstract mod-8 determinant and
cyclic-shift foundations are Lean-verified; the finite-field/root and
simultaneous-construction parts of this obstruction are not yet formalized.
