# Yamamura conjecture

Lean 4 research on the Galois groups of the truncated logarithmic polynomials

$$F_n(X)=1+\sum_{k=1}^{n}\frac{X^k}{k}\in\mathbb Q[X].$$

Yamamura's conjecture asserts that the Galois group of $F_n$ over the rationals is
isomorphic to the symmetric group on $n$ letters for every $n\ge 1$.
The fixed statement is [`Yamamura.conjecture`](Yamamura/Target.lean).
Follow [the root issue](https://github.com/porarrirr/yamamura-conjecture/issues/1) for route selection and [the research guide](research/README.md) for work in progress.

## 研究資料を探す

[研究案内・PRのテーマ別索引](research/README.md) から、ガロア群への帰着、局所計算、奇平方次数の相殺問題、有限検証などをたどれます。
[STATUS.md](STATUS.md) は [証明グラフ](research/proof_graph.json) に記録された進捗を示します。未統合の研究は [最新のPR一覧](https://github.com/porarrirr/yamamura-conjecture/pulls?q=is%3Apr+sort%3Acreated-desc) も確認してください。

| 目的 | 参照先 |
| --- | --- |
| 予想の正確な主張と既知の結果を確認する | [固定した定理](Yamamura/Target.lean) · [文献](research/literature.md) |
| 研究を始める前に重複や反例を調べる | [テーマ別索引](research/README.md) · [候補の記録方法](research/strategies/) · [失敗・反証](research/failures/) |
| Lean の証明を追加・検証する | [研究用モジュール](Yamamura/Research/) · [作業手順](AGENTS.md) · [検証スクリプト](scripts/verify.py) |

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

A final proof or refutation belongs in `Yamamura/Result.lean` as
`Yamamura.Result.proof : Yamamura.conjecture` or
`Yamamura.Result.refutation : ¬ Yamamura.conjecture`. The full endpoint audit is
`python3 scripts/verify.py --require-result`.

The research workflow and verification scripts come from the
[Lucchini 20.49 harness](https://github.com/porarrirr/lucchini-20-49/tree/677629d).
