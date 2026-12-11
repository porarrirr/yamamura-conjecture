# Checked Bézout certificates and interchangeable conductor-243 replay backends

Refs #1 (scope 7581858105), #537, #553, #555 and #559.
The fixed target and route are unchanged. These checks do not assert
a complete \(R_{243}\) gcd on the pinned giant cofactor.

## A different unit-gcd certificate

Let \(A\) be the integral harmonic polynomial, \(U\) the upper
cofactor, and \(G=X^{162}+X^{81}+1=\Phi_{243}\). In \((\mathbb Z/U)[X]\)
let \(A_0\) be its fold modulo \(X^{243}-1\).
To certify \(\gcd(U,\operatorname{Res}(G,A))=1\) it suffices to check
\((vA_0)\bmod G=1\) for one proposed polynomial \(v\).
The monic remainder identity gives a Bézout relation for \(A_0,G\),
and \(G\mid X^{243}-1\) transports the relation to the original
polynomial. Unit-resultant equivalence over a commutative ring
and monic resultant base change then prove the integer gcd.
`FoldedBezoutCertificate.conductor243_gcd_of_inverse` checks
this implication in Lean, including degree drop on reduction.
It does not assume \(U\) is prime or assert that the inverse exists.

Always validate the proposed inverse. In python-flint 0.9.0,
the raw `inverse_mod` call in \(\mathbb F_7[X]\) for
\(6X+2\) modulo \(X^2+X+1\) returned 1, which is not an inverse:
both polynomials vanish at 2. The Lean module also checks that
this input cannot admit a Bézout certificate. Conversely,
\(1+5X\) is invertible modulo \(X^2+1\) over \(\mathbb Z/35\),
as the verified hand inverse \(31(1-5X)\) shows, but a routine
may decline when it encounters the nonunit leading coefficient.
An error or unverified return is **inconclusive** on a composite
modulus. The control program checks both the xgcd identity and
the actual quotient product, plus independent schoolbook
verification of all returned inverses in the small tests.

## Durable FLINT tail as an interchangeable arithmetic backend

The FLINT program uses the same mixed-first cubic term ordering
and binary journal as the blocked C++ replay in #559. The state
is bound to both SHA-256 input digests and branch number; payload
digest, widths and canonical residues are checked. The file lock
and synced atomic replacement prevent competing writers and
accidental partial overwrite. The bounded backend can take over
after the first giant cubic stage and C++ can finish the same
journal if the alternate backend is unavailable.

Exact tests switched both ways over the composite toy modulus
\(487\cdot1459\), for a scheduled unit branch and a known nonunit
branch (gcds 1 and 487). Independent primitive-root products
matched and completed state files were byte-identical to the
C++ one-shot outputs. The pinned fold, reduced at three guard
primes, and 60 smaller exact root-product tests also agreed
with the checked polynomial unit test.

## Reproduce

```sh
python3 -m pip install --target /tmp/yamamura-flint python-flint==0.9.0
export PYTHONPATH="/tmp/yamamura-flint${PYTHONPATH:+:$PYTHONPATH}"
python3 Yamamura/Research/check_conductor243_bezout.py control --fold "$FOLD243"
python3 Yamamura/Research/check_conductor243_flint_hybrid_cli.py /tmp/checkpoint-243
python3 scripts/verify.py
```

Compile `/tmp/checkpoint-243` as recorded in #559, from a
checkout containing its C++ files. With a genuine existing
journal after the first cubic stage:

```sh
python3 -u Yamamura/Research/check_conductor243_flint_resume.py \
  actual "$JOURNAL" "$U" "$FOLD243" 2
```

This optional tail has a size gate: leaf coefficient count times
modulus bit length must be at most \(54\cdot16{,}000{,}000\).
It is based on a synthetic width-54 product at 16 million bits
(58.39 s, 3,351,696 KiB peak), **not** a general RAM bound.
It refuses to start the giant first stage. On synthetic
width-54 arithmetic with 4,000,000-bit coefficients, FLINT
took 15.38 s for a product and 10.10 s for a square;
checks against independent expression evaluation passed.
These are component timings, not a full replay measurement.

The inverse backend was deliberately **not** run on the pinned
75-million-bit modulus. At 299,974-bit synthetic moduli it took
27.97 s at degree 81 and 110.90 s at degree 162 (separate
product checks 1.00 s and 1.98 s). This is a certificate option,
not evidence the inverse search is cheaper than cubic descent.

Lean/Mathlib 4.36.0 and the ordinary verifier passed (4,202 Lake
jobs, kernel replay and axiom/import audit); eight Python harness
tests passed. Native checks and the resource observations are
not kernel inputs. The remaining substantive numeric question is
whether the two complete conductor-243 branch gcds are units.

## Lean verification status

`Yamamura.Research.FoldedBezoutCertificate` compiles under Lean 4.36 and is kernel-checked: a checked inverse of the folded polynomial modulo `X^162+X^81+1` transports through the 243-fold to a Bézout identity, and monic base change gives the integral resultant coprimality. Registered as graph node `folded-bezout-certificate-input`. The full pinned inverse and the giant gcd evaluations remain unformalized.
