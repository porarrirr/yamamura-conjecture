# 連続する88区間で奇平方の残余根を除く

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) と
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) に共通する有限範囲の結果。
$n=m^2$ とし、奇数 $m\ge3$ を考える。二つの境界を
$$
 a=\lceil\sqrt{6\cdot2^{38}}\rceil=1\,284\,239,\qquad
 b=\lceil\sqrt{6\cdot2^{126}}\rceil=22\,592\,555\,198\,148\,962\,257
$$
と置く。[結論の宣言](../../Yamamura/Research/OddSquareConsecutive.lean) は
`Yamamura.Research.OddSquare.Consecutive` 名前空間にある。

* `detects` は $a\le m<b$ で $n$ の上位3ビットが $110$ なら
  [第2帯域の検出素数](../../Yamamura/Research/OddSquareCriterion.lean) が存在することを示す。
  従って同じ素数 $p$ を使い、既存の `Detects.tower` から全ての $(mp^j)^2$ にも
  非平方性と対称群の結論が及ぶ。
* `residual_lower_bound` は既存の [Residual](../../Yamamura/Research/OddSquareReduction.lean)
  の定義を変えずに $m\ge b$ を導く。`symmetric_iff_tail` は全奇平方の対称群の命題を、
  この下限を満たす残余根での判別式の非平方性と同値にする。
* `certified_prefix` は $3\le m<b$ の全奇数で $\operatorname{disc}(F_{m^2})$ が有理数の平方でなく、
  $\operatorname{Gal}(F_{m^2}/\mathbb Q)\simeq S_{m^2}$ となることを示す。
  $b>2^{64}$ なので、符号なし64ビットに収まる奇数根を全て含む。
  既存の $m<a$ の定理と、上位3ビットが $110$ 以外のときの `outside` を併用する。

$b$ は次の未処理区間の入口である。この根が実際に残余集合に入るとは主張しない。
素数根と合成数根の両方に適用でき、GRH や解析的評価の仮定は使わない。

## 剰余の検査と停止条件

$k=38,\ldots,125$ ごとに $L=6\cdot 2^k, U=7\cdot 2^k$ と置く。
$a\le m<b$ で上位3ビットが $110$ なら $k=\lfloor\log_2 n\rfloor-2$ は
この範囲に入り、$L\le n<U$ である。検出素数が存在しないと仮定して矛盾を導く。

[PR #950 の一般補題](https://github.com/porarrirr/yamamura-conjecture/blob/0a0e7a77302b41d135affcdc3342b2cfeb6e2a70/Yamamura/Research/OddSquareLift.lean)
を同じパスに同一の内容で収録した。各段で $n\bmod T\in S$ を保つ。
初期値は $T=8,S=\{1\}$ である。素数 $r$ に対して法を $Tr$ に伸ばし、
$x=a'+jT$（$a'\in S,0\le j<r$）の全てを調べる。次のリストに残さない
$x$ では次のいずれかを確認する。

1. $x$ は法 $r$ で非平方である。$x=n\bmod Tr$ なら $x\equiv m^2\pmod r$ となり矛盾する。
2. 素数 $p\ge5$ と整数 $e>0$ で
   $2p^e\le L$, $U\le3p^e$, $2^{Tr}\equiv1\pmod p$ が成り立ち、
   $3(1+2^x)$ は法 $p$ で非平方である。$x=n\bmod Tr$ なら $p$ が $m$ を検出する。

[新しい停止判定](../../Yamamura/Research/OddSquareIntervalLift.lean) は
$T\ge U$ かつ $S\cap[L,U)=\varnothing$ である。このとき $n=n\bmod T\in S$ が
$L\le n<U$ に反する。最終リストが $\{1\}$ に戻る必要はなく、実際に51区間で複数の
剰余が残る。例えば $k=38$ の最終リストは $1$ と $1\,548\,675\,784\,657$ で、
両方とも $L=1\,649\,267\,441\,664$ より小さい。

## 証明書の探索と独立検査

CPython 3.12.16 の標準ライブラリで次をリポジトリ直下から実行する。

```sh
python3 Yamamura/Research/generate_consecutive.py
python3 Yamamura/Research/check_consecutive.py
lake build Yamamura.Research.OddSquareConsecutive
python3 scripts/verify.py --report .lake/consecutive.json
```

[探索](../../Yamamura/Research/generate_consecutive.py) は各区間全体に使える
$p\le7\,800\,000$ を求め、$d=\operatorname{ord}_p(2)$ の全素因数が許された範囲に
あるものを使う。$d/\gcd(d,T)=r$ で初めてその符号が使える。
複数の法を並行して保ち、同一の法に達した経路からは一つだけを残す。
$r\le13$ ではその段で符号が使えなくても次の段のために法を伸ばせる。
探索の幅、基数の上限、各段で調べる個数の上限は `settings` に記載した。
費用の式と枝の選択は発見用で、探索の完全性や最適性を前提としない。
通常の実行は生成した6ファイルの全文を照合する。`--write` で表を再生成できる。

[別の検査](../../Yamamura/Research/check_consecutive.py) は Lean の表を直接読み、
試し割り、平方剰余の列挙、周期で短縮しない冪剰余、Jacobi 記号で照合する。
次の数値はこの独立検査で集計した。

| 対象 | 個数 |
| --- | ---: |
| 新たに扱う88個の第3四半区間内の奇数根 | 2,185,096,801,786,325,513 |
| 持ち上げの段数 | 1,713 |
| 指定した $(p,e)$ の延べ数 | 5,688 |
| 異なる検出用素数（最大 7,786,231） | 4,301 |
| 調べた持ち上げ | 198,530 |
| 法 $r$ で非平方として落としたもの | 84,964 |
| その後の符号で落としたもの | 99,223 |
| 一段の通過数の最大値 | 261 |

Lean 4.36.0 と指定の Mathlib で各区間を個別に `decide +kernel` で検査する。
表は先頭の $k$ が 38, 58, 70, 81, 97, 111 の6モジュールに分割した。
$k=38$ から80と $k=81$ から125の二つに分け、各組で順に結論をつなぐ。
各段の検査は全ての持ち上げから残る剰余の列を一度だけ構成して表と照合する。
`next_of_fast` がこの照合から #950 の検査条件を導く。
一回のカーネル検査は原則として持ち上げ2,000通りまでとし、一段がそれを超える場合は
その段だけを検査する。`divide` が境界の法と残余リストをそのまま後半に渡す。

初版の最初の1区間の試験はコマンド全体で63.91秒、子プロセスの最大 RSS は1,161,400 KiB。
最初の20区間のビルドは一般補題を含め207.16秒、最大 RSS は2,384,444 KiB。
分割後の最初の20区間は一般補題を含め496.58秒、最大 RSS は1,508,264 KiB。
続く12区間は390.85秒、最大 RSS は1,742,736 KiB。所要時間は共有環境の負荷にも左右される。
[全88区間を含む検証](https://github.com/porarrirr/yamamura-conjecture/actions/runs/49956593254)
で結論のモジュールの直接インポートは4件、推移的なインポートは4,585件だった。
Python の正しさ、生成時間や表の大きさは定理の仮定に入らない。

## 残る問題

任意の $k\ge126$ でこの方法に必要な素数と周期がそろう保証はない。
特に検出に使う素数を有限個に固定し、それらの $p-1$ の公倍数を $D$ とすると、
$m\equiv1\pmod{2D}$ で全ての検査値は $9\bmod p$ になる。
この等差数列は十分大きい全ての第3四半区間に根を持つ。
従って固定表の反復では閉じず、可変の素数での一様な排除か、
残余根それぞれで全導手積が平方にならないことの証明がなお必要になる。
