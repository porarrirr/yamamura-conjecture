# Odd higher-degree orbit valuation without a large resultant

This is a formalization route for the higher-degree part of #371 and #380,
not a proof of the remaining third-quartile conjecture. The fixed target
and proof graph are unchanged.

Let (G,F) be integral polynomials with (G) monic. Factor (G=H Q)
modulo (p^{dr+1}), where (H) is monic of degree (d>0).
It is enough to check the monic remainder (Fmod H) modulo (p^{r+1}):
it must be (p^r V), where (V) and (H) are coprime modulo (p).
Also require (F) and (Q) to be coprime modulo (p). Then
(v_p(operatorname{Res}(G,F))=dr).
The proof extracts the normalized digit coefficientwise, so cancellation
never divides the full resultant in a ring with insufficient precision.
See `PrimePowerModularResultant.exact_weight_of_first_digits`.

For (p=11), the `Certified` interface requires a high-precision
geometric identity for (H), the Frobenius period at precision (121),
agreement with the monic band polynomial modulo 11 and a finite
bounded-prefix digit table. The first two checks are quotient-ring
identities, with no irreducibility assumption. They give divisibility of
the actual geometric polynomial at every multiple of the certified
exponent. A separate proof bounds the cleared truncated logarithm
remainder by the first two 11-adic layers. When (11\nmid n), separability
of the geometric polynomial makes the complementary resultant a unit.
The resulting theorem
`ElevenHenselOrbitEnd.exact_valuation_of_active_orbit` is exact, not a
lower bound. For odd square degrees, `discr_nonsquare_of_active_orbit`
converts the odd valuation into non-squareness of the actual rational
discriminant.

The independent Python 3 check reproduces all conditions for band 6
(degree 5, exponent 80,525; 110 cells) and band 8 (degree 7, exponent
9,743,585; 154 cells):
```sh
python3 research/experiments/eleven_hensel_orbits.py
```
The two concrete Lean instances of `Certified` are in
`ElevenHenselOrbitTables`. The module `ElevenHenselOrbitExamples`
connects them to the discriminant of every odd square degree under the
respective band, divisibility and unramified hypotheses.
`ElevenHenselOrbitGalois` composes with the Jordan/long-prime route to
obtain the full symmetric group for both families, including the two
explicit third-quartile examples
(n=1{,}336{,}715^2) and (n=22{,}127{,}681{,}535^2).
`PrimePowerTwoLayerPrefix` isolates the two-layer coefficient identity
for any prime (p) at (p^e\le n<p^{e+1}); it does not assert that
any other prime's finite orbit conditions have been discharged.
This route only addresses nonsplit active orbits under its explicit
hypotheses. It does not cover all square degrees, 11-ramified cases, or
produce a universal prime witness.

Baseline dependencies are unmodified sources from #213/#347 (shared
band infrastructure), #371 (`ElevenOddOrbits`), and #392
(`OddSquareUnitCancellation`).

## Pinned source dependencies and check

| Sources | Upstream commit used verbatim |
|---|---|
| Band resultant compression, integration, executable certificates, Euclidean resultant, p-adic band reduction, discriminant obstructions | `6bc0bdcbc226bb261d0e5448cb64a53da834badd` |
| Odd orbit and small inverse arithmetic | `b3e0857fba8a74137c0112c009a08b46b4710665` |
| Odd-square cancellation | `95439e0808c2d1c9602d492434fa38586552cdea` |
| Discriminant/Galois bridge and Jordan/long-prime dependencies | `b2db82efeb225adf1dd509b9f7b81ebd8269feea` |

Build with Lean 4.36.0 and Mathlib
`50810f72af7618bee62fe9800dc26e806c188703`.
The proof uses kernel reduction for the tables, not a trusted evaluation of
the Python implementation.
