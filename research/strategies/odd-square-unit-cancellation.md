# Cancel the square degree before reducing a band witness

For any odd square degree n=s², squareness of the actual rational
discriminant implies squareness of the integral cleared critical
resultant I. The discriminant identity with n≡1 mod 4 first gives
that n I is an integer square. Cancel the nonzero square s² over
the rationals. Since an integer that is a rational square is an
integer square, I is itself a square in ℤ.

The leading-band reduction of #106/#202 and executable resultants
of #347 yield I mod p = c^(n−1) times the small harmonic resultant,
with c nonzero mod p. The scalar c^(n−1) is a square because n is
odd. Thus the small resultant alone can be tested for nonsquareness.
In the older witness with the degree multiplying the mod-p residue,
the test returns zero whenever p divides s. Cancelling over ℚ
before reduction avoids this loss without ever dividing by zero
modulo p. This change does not address the genuinely singular
cases where the **reduced** residue is zero.

The Lean theorem
`OddSquareUnitCancellation.discr_nonsquare_of_reduced_band_residue`
covers any prime and any leading band with digit at least two,
including primes dividing the odd square root. The verifier
evaluates the small polynomial with kernel-supported arithmetic.
The explicit ramified sixth-band witness is

    p=11, e=13, k=47,
    s=15480773, n=239654332677529;
    executable small residue = 2 mod 11,
    previous degree times the small residue = 0 mod 11.

The actually ramified case lies in the hard third dyadic quarter.
Independent multiplication-matrix replay compares the full
geometric sum with the sum at the 11-free degree, checks that
both residues equal 2, and checks one positive and one zero
control. This is a new checked witness, not a proof that all
remaining degrees have a nonsingular local witness.

Exploration under root issue #1. The needed files from #106,
#124, #202, and #347 are exactly the blobs in #354 head
`be794c1c3d616ef9b69c2ac6da8415104d302a8f` (unchanged).
No changes to Target, Result, STATUS, proof graph, or workflow.

~~~sh
lake exe cache get Mathlib.RingTheory.Polynomial.Resultant.Basic Mathlib.Tactic
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/imports.json
python3 Yamamura/Research/check_odd_square_unit_cancellation.py
~~~
