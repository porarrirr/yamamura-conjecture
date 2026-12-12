# Complete collision exclusion at the actual strict-Q3 degree 79²

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7651782701).
This extends [the two support gates #783](https://github.com/porarrirr/yamamura-conjecture/pull/783)
and [the exact cross cut #785](https://github.com/porarrirr/yamamura-conjecture/pull/785).
It eliminates the entire simultaneous collision/sign scenario at one degree,
not at arbitrary odd squares. The harmonic constant term is 1 throughout
the degree-6241 computation.

## Exact statement

For $n=6241$, write $A=L_n F_n$ and
$$
 W+TJ=\prod_{x^{n}=1, x\ne1}(A(x)+T) \pmod {T^2}.
$$
Then $\gcd(W,J)=1$. In particular the support of primes with at
least two vanishing geometric critical coordinates is empty.
At all primes dividing $n$, the weight is a unit (the term indexed by
$q^2$ is the only unit coefficient modulo $q=79$); at other primes the
cyclotomic algebra is étale, so the product test applies. An empty set of
odd collision primes gives the two empty Hasse products $(+1,+1)$;
they do not equal the required pair $(-1,+1)$ in [#695](https://github.com/porarrirr/yamamura-conjecture/pull/695).
The degree is strictly in Q3 since $6144<6241<7168$.

The lower conductor pair has gcd 1 by #785. Its constant scalar
norm is coprime to the upper scalar norm by the projected Bézout
computation in that PR. Thus it remains to check the upper pair.
Here its constant and linear coefficients have 55,442,837 and
55,433,852 bits. Their **exact** integer gcd is **1**.
No finite prime range, factorization of either coefficient, or
probabilistic rank test is used. The normalized full discriminant
also has at least four distinct odd-valuation rational primes:
#785 gives two different lower ones (317 and an unnamed one above degree),
and the upper norm has valuation one at 137303 and a nonsquare cofactor
after division by that prime. Coprimality makes the four primes distinct.
Since the upper critical roots are primitive 6241-th roots, all prime
divisors of the upper norm are $1\bmod 6241$: an upper zero must be
unique geometrically, hence fixed by Frobenius. This last observation
also proves the additional upper prime is above degree.

## Polynomial norm through the degree-six period order

Take $\zeta=\zeta_{79}$, $g$ primitive mod 79, and the order-13
subgroup $H=\langle g^6\rangle$. Work in the cyclic ring
$\mathbb Z[X]/(X^{79}-1)$ and then quotient by the cyclotomic relation
$\sum_{i=0}^{78}X^i=0$. The canonical cyclic representative of any
cyclotomic integer is the one whose exponent-zero coefficient is zero (subtract
that coefficient from every slot). Automorphisms fix the exponent-zero
slot and permute the other slots, so the representative of an
$H$-fixed integer is constant exactly on the six cosets $g^i H$.
The six period indicators therefore form an integral basis. This
does not require a guessed index, a numerical embedding, or division
by 13 at any rational prime.

The structure constant for the coefficient of period $k$ in
$\eta_i\eta_j$ is the number of ordered pairs from those two cosets
whose sum equals $g^k$ mod 79, minus the number with sum zero.
The Galois generator acts by cyclic shift. The exact norm through
this basis uses only six coordinates, instead of 78 large polynomial
coordinates or a large Smith/Hermite matrix. The last product is
rational and all six period coordinates are the negative of that
integer; it suffices to compute just the first coordinate.
The same rules apply to first-order dual numbers. By norm
transitivity they keep both coefficients of the original upper pencil.
The peak coordinate after the order-13 descent has 9,240,473 bits.
On the tested run, the descent and upper gcd took roughly 68 and 106
cumulative seconds from the input checkpoint. The two degree-78
Smith/Hermite runs were not needed; a vertical run was killed before output.

For an independent terminal contraction, descend from the six-coordinate
pair to the quadratic period order, where $\eta^2=-\eta-20$.
In general for $\eta^2=t\eta-n_0$, put
$C=a+b\eta$, $D=c+d\eta$,
$W=a^2+tab+n_0b^2$, and $J=2ac+t(ad+bc)+2n_0bd$.
Modulo a nonramified prime at a norm zero, $J=0$ iff $bc-ad=0$:
$$
 bJ-2dW=(bc-ad)(2a+tb),\qquad
 (2a+tb)^2=4W+(t^2-4n_0)b^2.
$$
If $b=0$, then $W=0$ forces $a=0$. Otherwise both factors needed
for cancellation are units in the residue field. This covers
characteristic 2, with no division by 2. The theorem
`Yamamura.Research.PeriodQuadraticCollision.derivative_eq_zero_iff_area`
formalizes this field identity. Quadratic descent is a second terminal
calculation, not an independent construction of the input jet.

## Reproduction and audit boundary

Use Python 3.12, python-flint, and SymPy. The pinned checkpoint generator
and required Python helper `check_q79_relative_base.py` are at
[#785, ff88c4d](https://github.com/porarrirr/yamamura-conjecture/tree/ff88c4d61935246ae023278fcbeb65d603c02b2c/Yamamura/Research).
Put that helper on `PYTHONPATH`, then run:

```sh
YAMAMURA_JET_BLOCK_BYTES=125829120 python3 Yamamura/Research/check_q79_period_compression.py --checkpoint /path/to/relative-6241.bin --quadratic-control
python3 scripts/verify.py
```

The checkpoint SHA-256 is
`069516ba10ddaba8db1e38f45601a9665459d01264e745e5feb78bad6fcc8fdf`.
The script checks this before arithmetic. The seven actual small
$q^2$ and two constant-shift controls compare all available even-index
period norms with cyclotomic polynomial computations. Five further
split-prime checks at $n=6241$ evaluate all 6,162 upper roots directly,
without using the checkpoint, period products, or the gcd. They include
the single contact at 137303. The optional `--emit` directory records
both intermediate and scalar pairs; their SHA-256s in the supplied run are
`b9bd11dd7405cf4d60ea7157faaa5d439f47fa5ec56781c95f82e3fcca0a8093`
and `614324334c135aa3f5bcb8567edf51356f295222ab58d4d524d1576eef74f784`.

The 55-million-bit gcd, norm algorithm, and direct split checks are exact
Python/FLINT computations, **not Lean certificates**. The field identity
is separate Lean evidence. The first open obligation is a uniform
obstruction when the collision content is nontrivial, or a way to force
an independent odd valuation for every prescribed strict-Q3 square.
This proof neither assumes that collision content always equals 1
nor treats single-site signs as a global counterexample.
