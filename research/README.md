# 山村予想の研究案内

[固定した定理](../Yamamura/Target.lean) · [証明の進捗](../STATUS.md) · [親Issue](https://github.com/porarrirr/yamamura-conjecture/issues/1) · [文献](literature.md) · [作業手順](../AGENTS.md)

[証明グラフ](proof_graph.json) は採用した経路と証明義務を管理します。2026-12-12 の [main](https://github.com/porarrirr/yamamura-conjecture/tree/00c744462ecc6345bdaab4d24841d3acf07b9029) では経路は未選定で、登録された義務は `target` のみです。以下の索引は、各ブランチで提案された研究を探すためのものです。

## 何から読むか

| 調べたいこと | 読む順序と確認点 |
| --- | --- |
| 判別式の非平方性がなぜ必要か | [文献](literature.md) で帰着の仮定を確認し、[#117](https://github.com/porarrirr/yamamura-conjecture/pull/117) の判別式からガロア群への議論と、[#132](https://github.com/porarrirr/yamamura-conjecture/pull/132)・[#143](https://github.com/porarrirr/yamamura-conjecture/pull/143) の交代群を含むための議論を照合します。 |
| 非平方次数に残る仮定は何か | [#178](https://github.com/porarrirr/yamamura-conjecture/pull/178) の GRH を仮定した議論と [#223](https://github.com/porarrirr/yamamura-conjecture/pull/223) の解析的評価を仮定した帰着を区別し、[#298](https://github.com/porarrirr/yamamura-conjecture/pull/298) で必要な評価を確認します。 |
| 局所計算をどこまで深くできるか | [#202](https://github.com/porarrirr/yamamura-conjecture/pull/202) の帯域別の圧縮、[#248](https://github.com/porarrirr/yamamura-conjecture/pull/248) の特異点の付値、[#378](https://github.com/porarrirr/yamamura-conjecture/pull/378)・[#396](https://github.com/porarrirr/yamamura-conjecture/pull/396) の高精度計算をたどります。特定の素数で計算できることと、有効な素数の存在は別の課題です。 |
| 奇平方次数でどこに相殺が起きるか | [#539](https://github.com/porarrirr/yamamura-conjecture/pull/539) で判別式と円分ノルムの関係を確認し、[#717](https://github.com/porarrirr/yamamura-conjecture/pull/717)・[#719](https://github.com/porarrirr/yamamura-conjecture/pull/719) で平方を仮定したときの制約を調べます。[#721](https://github.com/porarrirr/yamamura-conjecture/pull/721) の $83^2$ での計算と [#726](https://github.com/porarrirr/yamamura-conjecture/pull/726)・[#727](https://github.com/porarrirr/yamamura-conjecture/pull/727) の $237^2$ での計算は、適用範囲を分けて読みます。 |

Q3 は、次数 $n$ が $2^k \le n < 2^{k+1}$ を満たすときの第3四分位 $\frac32 2^k \le n < \frac74 2^k$ を指します。区間の端点や例外の扱いは各PRの仮定を確認してください。

## テーマ別索引

2026-12-12 に取得した #2〜#727 の全726件です。すべて取得時点でオープンでした。複数のテーマにまたがる提案は主題を一つ選んで掲載しています。各ページでは小見出しごとにPR番号の降順で並べています。

[新着順ですべて見る](https://github.com/porarrirr/yamamura-conjecture/pulls?q=is%3Apr+sort%3Acreated-desc) · [下書き以外](https://github.com/porarrirr/yamamura-conjecture/pulls?q=is%3Apr+is%3Aopen+draft%3Afalse) · [下書き](https://github.com/porarrirr/yamamura-conjecture/pulls?q=is%3Apr+is%3Aopen+draft%3Atrue) · [CI失敗](https://github.com/porarrirr/yamamura-conjecture/pulls?q=is%3Apr+is%3Aopen+status%3Afailure) · [マージ済み](https://github.com/porarrirr/yamamura-conjecture/pulls?q=is%3Apr+is%3Amerged)

| 主題 | 合計 | 下書き | 通常 |
| --- | ---: | ---: | ---: |
| [ガロア群と判別式への帰着](prs/foundations.md) | 27 | 17 | 10 |
| [非平方次数・解析的評価・GRH](prs/analytic.md) | 29 | 24 | 5 |
| [固定した因子を持つ次数と無限族](prs/families.md) | 71 | 70 | 1 |
| [局所付値・分岐と特異点](prs/local.md) | 56 | 56 | 0 |
| [個別の素数と局所平方類](prs/primes.md) | 55 | 52 | 3 |
| [帯域別の判定と素数の選択](prs/bands.md) | 90 | 81 | 9 |
| [密度・篩法・短区間](prs/density.md) | 52 | 52 | 0 |
| [素因数の制約と衝突の上界](prs/support.md) | 83 | 82 | 1 |
| [円分ノルム・導手間の相殺](prs/norms.md) | 133 | 131 | 2 |
| [角成分・相互法則と二次体](prs/angular.md) | 65 | 64 | 1 |
| [有限範囲の検証と個別の次数](prs/certificates.md) | 65 | 59 | 6 |
| **合計** | **726** | **688** | **38** |

## 検証記録の読み方

各PRの取得時の先頭コミットとブランチ名を、[Lean verification](../.github/workflows/lean.yml) の `pull_request` 実行に照合しました。取得時の内訳は、成功 714 件、失敗 2 件、記録なし 8 件、未確定 2 件 です。最新の状態は各PRの Checks で確認できます。

- [#91](https://github.com/porarrirr/yamamura-conjecture/pull/91) と [#459](https://github.com/porarrirr/yamamura-conjecture/pull/459) は `lean-action` のステップで失敗しています。原因の確認には各行のCIログを使ってください。
- [#548](https://github.com/porarrirr/yamamura-conjecture/pull/548) では [旧版へのレビュー](https://github.com/porarrirr/yamamura-conjecture/pull/548#issuecomment-7579076131) が、$r \ne p$ から $r > p$ を導く箇所と計算範囲の記述を指摘しています。CIが成功していても、修正状況は別に確認してください。
- CIは対象の変更をビルドし、検証スクリプトを実行します。本文の数学的主張や外部計算の全体がLeanで証明されたかどうかは、定理の仮定・結論と再現手順を読んで判断します。

## 別ブランチを基点とするPR

以下の8件は `main` 以外をマージ先とするため、[現在のワークフロー](../.github/workflows/lean.yml) のPR実行対象から外れます。索引の矢印は「提出したPR → マージ先ブランチのPR」を表します。レビューでは右側の変更を先に確認してください。数学的な依存関係は本文と実際の宣言で確認します。

| 提出したPR | 基点のPR | マージ先ブランチ |
| --- | --- | --- |
| [#258](https://github.com/porarrirr/yamamura-conjecture/pull/258) | [#221](https://github.com/porarrirr/yamamura-conjecture/pull/221) | `devin/1796795463-verify-vendored-lean` |
| [#541](https://github.com/porarrirr/yamamura-conjecture/pull/541) | [#539](https://github.com/porarrirr/yamamura-conjecture/pull/539) | `dot/cyclotomic-resultant-integral-norm` |
| [#542](https://github.com/porarrirr/yamamura-conjecture/pull/542) | [#541](https://github.com/porarrirr/yamamura-conjecture/pull/541) | `dot/actual-angular-discriminant-selector` |
| [#543](https://github.com/porarrirr/yamamura-conjecture/pull/543) | [#541](https://github.com/porarrirr/yamamura-conjecture/pull/541) | `dot/actual-angular-discriminant-selector` |
| [#544](https://github.com/porarrirr/yamamura-conjecture/pull/544) | [#542](https://github.com/porarrirr/yamamura-conjecture/pull/542) | `dot/band-two-angular-five-lines` |
| [#546](https://github.com/porarrirr/yamamura-conjecture/pull/546) | [#545](https://github.com/porarrirr/yamamura-conjecture/pull/545) | `dot/primitive-mersenne-availability` |
| [#547](https://github.com/porarrirr/yamamura-conjecture/pull/547) | [#546](https://github.com/porarrirr/yamamura-conjecture/pull/546) | `dot/even-primitive-mersenne-availability` |
| [#549](https://github.com/porarrirr/yamamura-conjecture/pull/549) | [#544](https://github.com/porarrirr/yamamura-conjecture/pull/544) | `dot/nonnegative-odd-conductor-probes` |

## 研究を追加するとき

[最新のPR](https://github.com/porarrirr/yamamura-conjecture/pulls?q=is%3Apr+sort%3Aupdated-desc) と [失敗・反証の記録](failures/) を確認し、[候補の記録方法](strategies/) に沿って前提、範囲、残る課題を記述します。索引は取得時点の記録です。後続PRの確認には上の検索リンクを使えます。

索引を更新するときは前回以降のPRを主題別に振り分け、各番号が1回だけ登場することを確認します。更新したコミットに対応するCI実行、マージ先、下書き区分を再取得し、日付と集計も合わせます。証明グラフを変更した場合のみ、[手順](../AGENTS.md) に沿って `STATUS.md` を再生成します。
