# Yamamura conjecture

Lean 4 research on the Galois groups of the truncated logarithmic polynomials

$$F_n(X)=1+\sum_{k=1}^{n}\frac{X^k}{k}\in\mathbb Q[X].$$

Yamamura's conjecture asserts that the Galois group of $F_n$ over the rationals is
isomorphic to the symmetric group on $n$ letters for every $n\ge 1$.
The fixed statement is [`Yamamura.conjecture`](Yamamura/Target.lean).

## 研究を始める

**[研究案内](research/README.md)** に、奇平方次数の残余条件と現在の課題をまとめています。
最終定理は未解決です。[検証状況](STATUS.md) で各定理の仮定と未解決の依存関係を、
[Lean モジュール案内](Yamamura/Research/README.md) で証明と再現コマンドを確認できます。

過去の PR と反例は [研究アーカイブ](research/archive/README.md) から検索できます。

## Contributing

Read [AGENTS.md](AGENTS.md). Use the issue for the mathematical obligation and update
one working branch for related iterations. Include the precise hypotheses, remaining
claims and verification commands when submitting an independently usable result.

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

A final proof or refutation belongs in `Yamamura/Result.lean` as
`Yamamura.Result.proof : Yamamura.conjecture` or
`Yamamura.Result.refutation : ¬ Yamamura.conjecture`. The full endpoint audit is
`python3 scripts/verify.py --require-result`.

The research workflow and verification scripts come from the
[Lucchini 20.49 harness](https://github.com/porarrirr/lucchini-20-49/tree/677629d).
