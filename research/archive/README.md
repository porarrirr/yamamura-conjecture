# 研究アーカイブ · 2026-12-13

[今の研究課題](../README.md) · [全件の分類表](inventory.tsv) · [元のブランチと SHA](branches.tsv) · [失敗・反例の索引](failures.md) · [保存タグ](https://github.com/porarrirr/yamamura-conjecture/tree/research-snapshot-20261213)

#2〜#869 のうち、研究案内を作成した [#728](https://github.com/porarrirr/yamamura-conjecture/pull/728) を除く867件。
PR の議論は番号から、当時のコードは SHA から開ける。
「Lean収録」と同一ソースの判定は [統合時点](https://github.com/porarrirr/yamamura-conjecture/tree/1b0315622a58881a7d0373157cb9fe67e457481c) に固定した。以後の共通化や改名は反映しない。保存時の下書きは829件、通常は38件。
保存後の開閉やブランチの有無には依存しない。

## 検索する

通常の `rg` 検索では保存索引を除外する。過去の提案を調べるときは、リポジトリ直下で次のように対象を指定する。

```sh
rg --no-ignore -i 'collision|overlap' research/archive/prs/norms.md
rg --no-ignore -i 'fixed.prime' research/archive/failures.md
```

## 主題から探す

| 基礎・評価 | 局所計算 | 奇平方・相殺 |
| --- | --- | --- |
| [ガロア群と判別式 29](prs/foundations.md) | [局所付値・特異点 70](prs/local.md) | [円分ノルム 150](prs/norms.md) |
| [非平方次数・GRH 29](prs/analytic.md) | [個別素数 55](prs/primes.md) | [角成分と相互法則 110](prs/angular.md) |
| [固定因子と無限族 79](prs/families.md) | [帯域と素数選択 96](prs/bands.md) | [素因数と衝突 100](prs/support.md) |
| [密度と短区間 57](prs/density.md) | [有限検証 92](prs/certificates.md) | [障害の原資料 187](failures.md) |

## 分類の読み方

各行に主題を一つ、次の上から順に該当する区分を一つ付けた。
分類は再利用先を探すためのもので、数学的な正誤判定や全ての論証の査読を意味しない。

| 区分 | 件数 | 判断根拠 |
| --- | ---: | --- |
| 保守 | 2 | [#221](https://github.com/porarrirr/yamamura-conjecture/pull/221) とその上の [#258](https://github.com/porarrirr/yamamura-conjecture/pull/258)。検証境界と外部 GRH プロジェクトは別途レビュー |
| 要再検証 | 3 | #91、#459 の CI 失敗と [#548 のレビュー](https://github.com/porarrirr/yamamura-conjecture/pull/548#issuecomment-7579076131)。後者では異なる素数の大小比較と計算範囲を再確認 |
| Lean収録 | 11 | 変更した Yamamura 配下の Lean ファイルが全て同じパス・同じ Git blob で本統合に存在 |
| 同一ソース | 137 | 上と同じ判定で、変更した Lean ファイルの全てが後続 PR の差分に含まれる。該当番号は `same_lean_in`。文章や計算まで同一とは限らない |
| 再利用候補 | 28 | 他の通常 PR。必要な補題を取り出し、仮定と現在の import を再検査 |
| 障害記録あり | 158 | 残りのうち research/failures に変更のあるもの。失敗した補助主張の適用範囲を確認 |
| 探索資料 | 528 | その他の下書き。仮説、計算範囲、条件付きの結論を元の記録で確認 |

CI は PR の head ブランチ名と SHA の両方が一致する Lean verification 実行に限定した。
成功857件、失敗2件、対象外8件。main 以外を基点とする #258、#541〜#544、#546、#547、#549 の
基点は分類表の `base` とブランチ表を照合する。#163 の GitHub 側の pull ref は一つ前のコミットを指すため両方を保存した。
4本の PR 未作成ブランチも保存した。うち [偶剰余次数](https://github.com/porarrirr/yamamura-conjecture/tree/7f72e2a77649d040040e0407c0e32e7d2fd1f937) と [素数平方の相対偶奇](https://github.com/porarrirr/yamamura-conjecture/tree/4b0dd8009dd7af350ab6aa913516b41d8d2478a5) は独自の作業を含む。

## ソースを復元する

保存タグは元の全873ブランチの履歴を親に持つ独立の保存用コミットを指す。
main の祖先にアーカイブ全体を取り込む必要はない。以下は #796 の例。

```sh
git fetch origin tag research-snapshot-20261213
python3 research/archive/check.py --git
sha=$(awk -F '\t' '$3 == 796 {print $2}' research/archive/branches.tsv)
git show "$sha:Yamamura/Research/OddSquareReduction.lean"
git branch recover/796 "$sha"
```

`git branch` は手元に参照を作り、作業中のファイルを変更しない。タグを取得せず索引だけ検査するときは
`python3 research/archive/check.py` を使う。タグ内の空欄はこのブランチ表では `-` と表記した。
