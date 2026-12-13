# Prime-unbounded order 17787 append at 231²

Continuing [the exact collision ledger](packet-collision-ledger.md) and
[the streamed wild projection](wild-section-projection.md), for
n=53361 and A=LCM(1,...,n)F_n. The previous exact 24-packet seal is an
input, not rederived by the last GCD. Write W=Res(Phi_17787,A), J for
the coefficient of t in Res(Phi_17787,A+t), M for the prime-to-2n part
of |W|, and P24 for the previously verified prime-to-2n norm product.

At any p not dividing 2n, the roots in each packet are simple and
the primitive packets have disjoint roots. Thus internal contacts in
order 17787 of multiplicity at least two require p to divide both M
and J, and cross contacts with the old union require p to divide
both M and P24. The exact remainder-first GCD is
`gcd(M, ((J mod M)(P24 mod M)) mod M)`. **The combined gcd is exactly 1, hence both internal and cross gcds are 1**. The 25-packet union therefore still has the unique tame collision prime 43. Only order 53361 remains; no all-site verdict is claimed.
This assertion concerns all rational primes, not just a search interval.

## Immutable evidence and replay

| Record | Integer bit lengths | Evidence |
|---|---|---|
| Absolute W | 711234861 | Magnitude SHA-256 `c78a13bf4c3041df89346ace0fe305c5c053c78aaf08c45f42f468e3c245ce2e` |
| Absolute J | 711157901 | Magnitude SHA-256 `572551212b40167dbd22502283da6d0b9d6948c2ee49d2529900ecaebfd8ad52` |
| Sealed old product P24 | 1262364474 | Tensor SHA-256 `473056dd74b67371ffe5c11248ec6bf2d220b9c2f780e299c70159e414bcac78` |
| Absolute W,J stored as one record | — | Tensor SHA-256 `12b360eec5274d8fe16cedf016d8d253276165cf9ff6954dacbb65e2cc1dc756` |
| New P25 | 1973599335 | Tensor SHA-256 `42214030c00541308c696354eb34aebb80feb3237d44fb93831e848f27e1e098` |

The actual two raw conductor-121 halves and relative conductor-11
norm/jet were independently checked against direct finite-field
products in the original harmonic quotient at 998244353, 1000000007,
1000000009. The conductor-11 calculation required 924 Galois
translates at each control prime. The real degree-five Bareiss
terminal took 580.007 s, peak 3,001,356 KiB, and the final signed
integer norm and first jet also pass all three unrelated
resultant/trace controls. Exact big-integer arithmetic is performed
externally in FLINT. Lean verifies the algebraic reduction in the
ledger, not these huge integer multiplications or GCD.

When the verified old seal and packet record are already available,
the compact append replay is:

```sh
python3 Yamamura/Research/check_compact_sealed_packet.py /path/to/pinned_tensor_helper.py \
  --conductor 17787 --sealed sealed-24-product.tensor \
  --sealed-sha256 473056dd74b67371ffe5c11248ec6bf2d220b9c2f780e299c70159e414bcac78 \
  --packet packet-17787.tensor \
  --packet-sha256 12b360eec5274d8fe16cedf016d8d253276165cf9ff6954dacbb65e2cc1dc756 \
  --extend sealed-25-product.tensor
```

This replay does not prove the input seal by itself. For an independent
proof from harmonic coefficients, regenerate the exact old per-packet
records in the ledger route and replay the norm/projected jet before
the compact append. There is no change to Target, Result, graph,
workflow, toolchain or verifier.
