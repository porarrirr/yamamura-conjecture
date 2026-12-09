# Yamamura conjecture

Lean 4 research on the Galois groups of the truncated logarithmic polynomials

$$F_n(X)=1+\sum_{k=1}^{n}\frac{X^k}{k}\in\mathbb Q[X].$$

Yamamura's conjecture asserts that the Galois group of $F_n$ over the rationals is
isomorphic to the symmetric group on $n$ letters for every $n\ge 1$.
The fixed statement is [`Yamamura.conjecture`](Yamamura/Target.lean).
See [the research status](STATUS.md), [the root issue](https://github.com/porarrirr/yamamura-conjecture/issues/1),
and [the literature](research/literature.md).

## Contributing

Read [AGENTS.md](AGENTS.md) for the research workflow. Draft PRs are welcome
for prose arguments and Lean candidates, including from environments without Lean
and when verification fails. State the verification status and how to reproduce
the first unresolved goal or error.

## Verify locally

Install Elan. The project pins Lean and Mathlib to v4.36.0. Run the following from the repository root.

```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The verifier builds the project, replays the Lean modules, and audits the fixed
statement, proof graph, and any final theorem. When the graph changes, regenerate
[STATUS.md](STATUS.md) with `python3 scripts/generate_status.py`.

The vendored compact GRH proof in `vendor/grh-compact` is an independent Lake
project and is intentionally outside the root verifier. To check it, run
`cd vendor/grh-compact && lake exe cache get && lake build`; its axiom audit is
`lake env lean scripts/PrintAxioms.lean`.

A final proof or refutation belongs in `Yamamura/Result.lean` as
`Yamamura.Result.proof : Yamamura.conjecture` or
`Yamamura.Result.refutation : ¬ Yamamura.conjecture`. The full endpoint audit is
`python3 scripts/verify.py --require-result`.

The research workflow and verification scripts come from the
[Lucchini 20.49 harness](https://github.com/porarrirr/lucchini-20-49/tree/677629d).
