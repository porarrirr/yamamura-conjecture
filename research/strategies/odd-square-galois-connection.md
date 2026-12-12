# Exact odd-square discriminant-to-Galois connection

Primary role: integration and verification. Scope: [root issue #1](https://github.com/porarrirr/yamamura-conjecture/issues/1). This integration leaves `Target.lean`, the proof graph, the selected route, the toolchain and verification files unchanged.

## Exact mathematical result

Let

\[
F_n(X)=1+\sum_{k=1}^{n}\frac{X^k}{k}.
\]

For every integer `m >= 3`, the new module proves that `F_(m^2)` is irreducible and separable, that its discriminant is nonzero, and that its natural Galois action contains the alternating group. Consequently

\[
\operatorname{Disc}(F_{m^2})\notin\mathbb Q^{\times2}
\quad\Longrightarrow\quad
\operatorname{Gal}(F_{m^2}/\mathbb Q)\cong S_{m^2}.
\]

Neither separability nor alternating containment is an assumption of this endpoint. The exact uniform odd-square statement requested by the user is an explicit hypothesis in `galois_all_odd_squares_of_discriminant_obstruction`.

**This is an integration result, not a proof of the uniform discriminant hypothesis or a new arithmetic witness.**

The argument uses the existing two-long-prime irreducibility theorem. For `m >= 4`, the degree is at least 16, so the two-prime interval theorem for every degree at least 12 applies. For `m = 3`, the two explicit primes 5 and 7 give irreducibility in degree 9. The existing local-degree construction and Jordan theorem then give alternating containment uniformly, including degree 9. Characteristic zero gives separability; the derivative resultant identity shows the discriminant is nonzero.

`IsNonzeroRationalSquare a` is defined as `exists r : Q, r != 0 and a = r^2`. The module proves its equivalence with Lean's `IsSquare a` whenever `a != 0`, and proves that nonzero premise for the actual discriminant. Thus the nonzero-square notation in the user's question has not silently replaced the stronger Lean proposition at zero.

## Pinned prerequisites

These four files are copied unchanged from three existing PRs. Their mathematical results are credited to those PRs; this module does not claim them as new.

| PR | Immutable head | File | Git blob |
| --- | --- | --- | --- |
| [#117](https://github.com/porarrirr/yamamura-conjecture/pull/117) | `e5a1731966538a1850e8a373952104946b1224af` | `DiscriminantGaloisBridge.lean` | `f14cd97c58f4fe51f23752f08271e06217312967` |
| [#132](https://github.com/porarrirr/yamamura-conjecture/pull/132) | `f052c6636c8086126981e89080c6bbb47b9a94ee` | `JordanPrimeInterval.lean` | `38d6e7ba21368be4ab7b44faae498e1a5484bfa5` |
| [#132](https://github.com/porarrirr/yamamura-conjecture/pull/132) | `f052c6636c8086126981e89080c6bbb47b9a94ee` | `JordanPrimeCycle.lean` | `ee0e59f5ba9b343f3682be45e200343cefa2e1e2` |
| [#143](https://github.com/porarrirr/yamamura-conjecture/pull/143) | `4e75dae8d30a3fc0026882dd989221b5ca18fc45` | `LongPrimeLocalDegree.lean` | `cf9143d2457e6fccc368c911c64f4226a6dcb566` |

The new consumer is `Yamamura/Research/OddSquareGaloisConnection.lean`. It uses `import all` for the existing discriminant bridge to make its original root-action definitions available to Lean 4.36's module elaborator. The copied files, including their upstream attributions, are unchanged.

## What this does not establish about the full conjecture

Proving the user's hypothesis would establish the symmetric Galois group in **every odd square degree** through this checked endpoint. It is not, by itself, a checked unconditional proof for every integer degree.

The existing [#223](https://github.com/porarrirr/yamamura-conjecture/pull/223), pinned at `0b0da0b20e39172613108e07e35e0c6069467a98`, keeps two analytic statements as ordinary theorem arguments:

\[
|\psi(x)-x|\le \frac{\sqrt{x}(\log x)^2}{24}\qquad(x\ge100),
\]

and, for squarefree `d > 1`, `d = 1 mod 4`,

\[
|\Psi_d(x)-x|\le\sqrt{x}\left[
\left(\frac{\log x}{6}+2\right)\log d+
\frac{(\log x)^2}{12}+4\right],
\]

where

\[
\Psi_d(x)=\sum_{1\le k\le x}(1+\operatorname{Jacobi}(k,d))\Lambda(k).
\]

Its all-nonsquare-degree consumer remains conditional on these estimates. [#250](https://github.com/porarrirr/yamamura-conjecture/pull/250), pinned at `9433882561a1ce327cf8e9e9d10279b20044d177`, records a temporary composition for all degrees `n >= 8` that still takes both estimates and the remaining odd-square obstruction as hypotheses. That composition also distinguishes the unresolved formal integration of degrees 4 through 7. These hypotheses must not be erased when connecting a future odd-square proof to the full fixed conjecture.

## Verification

Lean and Mathlib: v4.36.0. The four prerequisite source hashes match the table exactly.

Commands:

```sh
lake build Yamamura.Research.OddSquareGaloisConnection
lake env leanchecker --verbose Yamamura.Research.OddSquareGaloisConnection
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The targeted build passed (Lake reported 5,683 jobs, including cached jobs). The new module's independent `leanchecker` replay passed. A separate `#print axioms` inspection of `irreducible_square`, `alternating_square`, `discriminant_square_ne_zero` and `galois_all_odd_squares_of_discriminant_obstruction` reports only `propext`, `Classical.choice`, and `Quot.sound`.

The enclosing task also ran `lake exe cache get` successfully (9,117 files already decompressed), all eight repository tests successfully, and `python3 scripts/verify.py --report .lake/odd-square-imports.json` successfully. The full verifier reported 5,684 Lake jobs, replayed all five research modules and the fixed Target, passed its axiom/import audit, and explicitly reported `Yamamura conjecture: open`. The warm verifier took 20.407 seconds with 3,550,424 KiB peak child RSS measured by Python's `resource.getrusage`. The new module has 5 direct and 4,554 transitive imports. An initial attempt to measure with `/usr/bin/time` failed because that executable was absent; the successful Python-measured invocation ran the unchanged verifier.

An independent source review checked the exact nonzero-square predicate, the degree-nine hypotheses, the absence of circular discriminant assumptions, and all four source pins. It also compared #250 and confirmed that this is a standalone integration, not new degree coverage or the first Galois connection. The full conjecture has no final endpoint in this branch, so `--require-result` is not claimed.

The unresolved arithmetic problem and the exact positive-integer normalization are recorded in [the core-obligation note](odd-square-core-obligation.md).

First unresolved mathematical goal: construct an unconditional proof of `forall m >= 3, Odd m -> not IsNonzeroRationalSquare (truncatedLog (m^2)).discr`. The uniform theorem above consumes this exact assertion when supplied.
