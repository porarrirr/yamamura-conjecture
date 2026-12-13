# Stream wild sections without assembling a giant conductor record

Continuation of [#857](https://github.com/porarrirr/yamamura-conjecture/pull/857).
This is an exact resource fallback for the two outstanding absolute cuts at
231², not a new cut.

For prime \(q\), write the operands in the basis
\(\sum_{i=0}^{q-1} X^i A_i(Y)\) with \(Y=X^q\).
The relation is exactly \(\Phi_{q^2}(X)=\Phi_q(Y)\).
The wild conjugation \(X\mapsto X^{1+qk}\) rotates low exponents in row \(i\)
by \(ki\) modulo \(q\), without changing the row. The product row \(r\)
is the sum over \(i\) of \(Y^{\lfloor(i+j)/q\rfloor} A_i(Y) B_j(Y)\),
where \(j=(r-i)\bmod q\); apply the same formula to the two first-jet
cross products. Both exponent identities are kernel-checked.
A full product can be emitted as separately computed rows. If the product
is the complete relative norm it is Galois invariant, so only row zero
is needed. Closing all rows or just the invariant row therefore uses
only the two source sections for each term, not both high-ring records
in memory. The signed exact record contains the value and first jet
separately; no finite-precision numerical rounding is used.

The Python helper accepts both indexed original records and digested
separate-row manifests. Use \(k=5\) to translate the six-factor half at
the pending \(121\to11\) step; the raw six-factor half has not yet been
translated. A staged product row can be interrupted between terms.
The manifest binds source bytes, row, rotation and conductor, so a restart
cannot silently mix unrelated halves. Independent row files can be
materialized only when needed. For a giant source use `--split SOURCE
--row I --output ROW` to create one section at a time, rather than
duplicating the full record on disk. A split manifest is an object with
`format="wild-q2-section-directory-v1"`, `prime=q`, and
`sections=[{"path":...,"sha256":...},...]` in row order. The exact small
replay exercises reconstruction from all independently emitted rows.

Replay small tests (including a split-file-only recovery):
```sh
python3 Yamamura/Research/check_streamed_wild_close.py /path/to/pinned/tensor_helper.py
```

The actual recorded degree 53361 order-17787 source at conductor 121
also serves as a larger independent control: multiply the source by its
exponent-56 conjugate and compute row 3. The absolute modular replay multiplies
polynomials in the full conductor-121 quotient, projects after
multiplication, and compares the two coefficients arrays at three
machine primes. The two commands are:
```sh
python3 Yamamura/Research/check_streamed_wild_close.py /path/to/pinned/tensor_helper.py --prime 11 --left 121.tensor --right 121.tensor --shift 5 --row 3 --parts check3 --output row3.tensor
python3 Yamamura/Research/check_streamed_wild_actual_control.py /path/to/pinned/tensor_helper.py 121.tensor row3.tensor
```

This controls modular residues, not a large exact integer claim for
either missing absolute support. The streaming method changes working
storage, not the mathematical definition; it is not claimed faster.
