# Explicit formulas for the compact C² reduction (#872)

This directory contains the 71-module import closure needed for the two complex explicit formulas, not a proof of the Dirichlet GRH and not the entire upstream project. The entry point for Yamamura is [WeilSourceBridge.lean](../WeilSourceBridge.lean).

## Provenance and scope

- Source: [Anthropic, PBC and contributors, formal-math/zeta23](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23), revision `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, originally targeting Lean 4.33.0-rc2.
- [LICENSE](LICENSE) and [NOTICE](NOTICE) are retained. The files in `FromPNTPlus` retain the upstream provenance of the portions derived from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/6a380f0c4658c04a420a9eb00b1ed62a1e3fde01).
- [sources.json](sources.json) maps every source path and original SHA-256 digest to the relocated Lean module name and local SHA-256 digest. Each relocated file is marked as modified. For example, `Zeta23.WeilEF.Main` is imported as `Yamamura.Research.WeilSource.WeilEF.MainCore`. The suffix makes every checked module name distinct from every directory prefix, preventing redundant multi-module prefix replays.
- The theorem namespaces are unchanged. The Lean 4.36 port omits unneeded sections and their imports, updates APIs for continuous and differentiable operations, product and logarithmic derivative formulas and set predicates, and factors symmetric line integration into `fold_symmetric_integrals`. It does not change the formulas for the actual zeros, analytic multiplicities, prime sums, gamma terms or Fourier transform.
- The scope of this code is isolated from the earlier conditional reductions: import the bridge only where the two formulas are to be supplied. As in the upstream development, `Prelude/InstancePrioritiesCore.lean` demotes `LieAlgebra.toModule` for coherence of real/complex normed-space instances; this affects descendants. No package-wide option, toolchain, verifier, workflow or target is changed.

## What is proved and what is not

`Zeta23.WeilEF.EF_lit_zetaZeroConfig` supplies the zeta formula and `Zeta23.ThmE.EF_lit_chi_L` supplies the primitive-character formula at modulus greater than one. The bridge applies them to the two definitionally matching interfaces from [WeilNormalization.lean](../WeilNormalization.lean). [WeilArch.lean](../WeilArch.lean) and the Fourier and digamma calculations then give `Yamamura.Research.WeilNormalization.compactWeil436port : CubicTest.CompactWeil` with no analytic hypothesis.

The direct Galois conclusions for every positive degree outside squares of residual roots (`symmetric_outside_residual436port`) and in the precise range of #872 (`symmetric_except_odd_squares436port`), and the equivalence with the remaining odd-square question, **still require** `QuadraticCharacters.ZerosOnLine`. The statement `zeroLocationShape436port` only checks its exact type. [The separate proof project in #258](https://github.com/porarrirr/yamamura-conjecture/pull/258) is not imported here. The final sufficient implication also requires `OddSquare.ResidualWitness`, an odd valuation in the **entire** conductor product for each residual odd square. Neither this arithmetic premise nor the final target is proved by these sources.

## Reproduction

Run from the repository root with the pinned Lean 4.36.0 and Mathlib revision, starting from source:

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build Yamamura.Research.WeilSourceBridge
python3 -m unittest discover -s tests
python3 scripts/generate_status.py --check
LEAN_NUM_THREADS=1 python3 scripts/verify.py --report .lake/imports.json
```

The ordinary verifier checks source paths and disallowed constructs, replays the project modules, audits the project's axioms and the registered graph links, and checks generated status. It is distinct from the final-result audit of a completed, merged proof.
