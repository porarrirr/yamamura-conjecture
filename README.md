# Yamamura conjecture

Lean 4 research on the Galois groups of the truncated logarithmic polynomials

$$F_n(X)=1+\sum_{k=1}^{n}\frac{X^k}{k}\in\mathbb Q[X].$$

Yamamura's conjecture asserts that the Galois group of $F_n$ over the rationals is
isomorphic to the symmetric group on $n$ letters for every $n\ge 1$.
The fixed statement is [`Yamamura.conjecture`](Yamamura/Target.lean).
Follow [the root issue](https://github.com/porarrirr/yamamura-conjecture/issues/1) for route selection and [the research guide](research/README.md) for work in progress.

## 現在の研究

**最終定理は未解決です。** 奇平方次数については [残余集合への帰着](Yamamura/Research/OddSquareReduction.lean) と
[全導手積から対称群への条件付き証明](Yamamura/Research/OddSquareConductor.lean) を収録しています。

| 目的 | 参照先 |
| --- | --- |
| 次の証明課題を選ぶ | [研究案内](research/README.md) · [素数根 #870](https://github.com/porarrirr/yamamura-conjecture/issues/870) · [合成数根 #871](https://github.com/porarrirr/yamamura-conjecture/issues/871) |
| 何が証明済みか確認する | [STATUS](STATUS.md) · [Lean モジュール案内](Yamamura/Research/README.md) · [既存結果の接続 #872](https://github.com/porarrirr/yamamura-conjecture/issues/872) |
| 過去の成果を再利用する | [867件の研究索引](research/archive/README.md) · [失敗・反例](research/archive/failures.md) · [文献](research/literature.md) |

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
