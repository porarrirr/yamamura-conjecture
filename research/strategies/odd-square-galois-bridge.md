# 奇平方次数の判別式と対称群を結ぶ同値定理

[親 Issue #1](https://github.com/porarrirr/yamamura-conjecture/issues/1) の
`target` に対する形式化。経路は未選定。以下で $F_n=1+\sum_{j=1}^n X^j/j$、
$D_n=\operatorname{disc}(F_n)$ と書く。

## 証明できた範囲

[OddSquareReduction.lean](../../Yamamura/Research/OddSquareReduction.lean) の
`Yamamura.Research.OddSquare` 名前空間で次を示した。

* `galois_iff_units` は全ての整数 $m\ge3$ で
  $\operatorname{Gal}(F_{m^2}/\mathbb Q)\simeq S_{m^2}$
  と $D_{m^2}\notin\mathbb Q^{\times2}$ の同値を与える。ここでは偶数も許す。
* `nonsquare_prefix` と `symmetric_prefix` は **奇数 $3\le m<1\,284\,239$ の全て**で両辺を証明する。
* `outside` は奇数 $m\ge3$ で $m^2$ が二進区間の第3四分位に入らなければ、上限なしに非平方性を与える。
* `towers` は上記有限範囲のうち第3四分位に入る $m\ge7$ の全124,207個について、
  ある素数 $p\le10^4$ が存在し、**全ての** $a\ge0$ で $mp^a$ を根とする次数
  $(mp^a)^2$ について両辺が成立することを示す。素数は $m$ に依存してよい。
* `nonsquare_iff_residual` と `symmetric_iff_residual` は、奇数 $m\ge3$ に対するそれぞれの全称命題を末尾の同一の残余命題に帰着する。残余命題は未証明。

## ガロア群への接続

[OddSquareGalois.lean](../../Yamamura/Research/OddSquareGalois.lean) では
$n=9$ または $n\ge12$ を扱う。区間 $(n/2,n)$ の異なる二素数を取る。
$n=9$ では $5,7$、大きい次数では #132 の存在定理を使う。
各素数 $p$ で $\mathbb Q_p$ 上の既約因子の次数は $p,n-p$ となる。
二組の次数が両立しないため $F_n$ は $\mathbb Q$ 上既約であり、従って分離的である。
さらに $n/2<p\le n-3$ の素数があり、その局所次数から $p$ がガロア群の位数を割る。
推移性と Jordan の定理から自然な根への作用は $A_n$ を含む。
#117 の判別式の定理により、非平方なら奇置換も含む。

逆向きには抽象群の同型から自然な作用の全射性を示す。作用は忠実で、分離性から
根はちょうど $n$ 個なので、両群の位数が等しい。従って互換を与える自己同型がある。
根の Vandermonde 行列式に最高次係数の $n-1$ 乗を掛けた元を $w$ とすると、
$w\ne0$、$w^2=D_n$ であり、その自己同型は $w$ を $-w$ に移す。
$D_n$ が有理数の平方なら $w$ は有理数となり矛盾する。
分離性から $D_n\ne0$ なので、Lean の `¬ IsSquare` と非零有理数の平方の排除は同値である。

## 素数冪による判定

$n=m^2$、$m$ は奇数とし、$G_n=F_n'=1+X+\cdots+X^{n-1}$、
$L=\operatorname{lcm}(1,\ldots,n)$ とおく。$n\equiv1\pmod8$ なので

$$
D_n=n L^{-(n-1)}\operatorname{Res}(G_n,LF_n).
$$

前の因子は非零有理数の平方である。従って整数の終結式が平方でないことを示せばよい。
この順序で平方因子を除くので $p\mid m$ でも有効である。

$p\ge5$ を素数、$q=p^e$、$e\ge1$、$2q\le n<3q$ とする。
法 $p$ で $LF_n$ に残る項は次数 $q,2q$ のみで、
$c=L/(2q)\not\equiv0\pmod p$ とすれば $LF_n\equiv(cX(X+2))^q$ となる。
$G_n$ はモニックで次数が偶数だから、終結式は法 $p$ で

$$
(c^{n-1}G_n(0)G_n(-2))^q
= c^{n-1}(2^n+1)/3.
$$

従って $3(2^n+1)$ が法 $p$ で非平方なら $D_n$ は非平方である。
これが [OddSquareCriterion.lean](../../Yamamura/Research/OddSquareCriterion.lean) の
`Detects` である。$m$ を $mp^a$ に置き換えると $e$ を $e+2a$ に取れて、
$2^{np^{2a}}=(2^n)^{p^{2a}}=2^n$ が有限体で成立する。これで同じ素数が全ての $a$ に使える。

$m=5$ は別に扱う。$n=25$ では第2帯域の素数 $11$ で上の剰余が零になる。
法 $7$ では $LF_{25}=5(X+X^2/2+X^3/3)^7$ であり、
#203 の漸化式と $5^{24}=1$ により終結式は $3$ となる。
$3$ は法 $7$ で非平方である。
[OddSquareFive.lean](../../Yamamura/Research/OddSquareFive.lean) は実際の分母の除去と終結式の次数の調整も検査する。

## 区間と証明データ

$k=\lfloor\log_2(m^2)\rfloor-2$ とする。#227 の法8の定理で残るのは
$6\cdot2^k\le m^2<7\cdot2^k$ の場合である。
$m\ge7$ なら $k\ge3$、$m<1\,284\,239$ ならこの区間では $k\le37$。
各区間の最初の奇数から順に $16p+e$ を18ビットずつ詰め、512個以下の組に分割した。
[OddSquareCheck.lean](../../Yamamura/Research/OddSquareCheck.lean) は
素数性、帯域の上下限、Euler 判定、奇数の連続性、区間両端の被覆を検証する。
素数性は $p\le b^2$ と $\gcd(p,b!)=1$ を使う。指数は $p-1$ を法として縮める。
生成した整数は証明への入力に過ぎず、各組を `decide +kernel` で検査した。
#399 の $m\le61\,304$ までの検証と重なる部分も独立に再計算した。

Lean と Mathlib は v4.36.0、Python は 3.14.5。リポジトリ直下で再現できる。

```sh
lake exe cache get
python3 Yamamura/Research/check_odd_square_windows.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/odd-square-imports.json
```

証明書を作り直す場合だけ `generate_odd_square_windows.py` を使う。上の検査スクリプトは平方の二進表記が 110 で始まる根を直接列挙し、試し割りと Jacobi 記号で照合する。
使用素数は227個、最大は6869、$p\mid m$ は3,855件。範囲の差、重複、誤った判定はエラーとなる。

以下の数値は #796 の記録。依存モジュールのビルド後、4個の区間モジュールを合わせたローカルの
`/usr/bin/time -l lake build` は35.80秒、報告された最大 RSS は1,218,576,384バイト。
各区間モジュールの明示的な import は `OddSquareCheck` であり、検証レポートの集計では直接2、推移的4,563。
全体の再検査と公理監査は353.12秒、報告された最大 RSS は3,028,582,400バイト。

## 再利用した Lean ソース

下表は #796 取り込み時の出典。現在の係数・次数・微分の証明は [TruncatedLogBasic](../../Yamamura/Research/TruncatedLogBasic.lean) に集約した。

| PR | コミット | モジュール |
| --- | --- | --- |
| [#117](https://github.com/porarrirr/yamamura-conjecture/pull/117) | `e5a1731966538a1850e8a373952104946b1224af` | DiscriminantGaloisBridge |
| [#132](https://github.com/porarrirr/yamamura-conjecture/pull/132) | `f052c6636c8086126981e89080c6bbb47b9a94ee` | JordanPrimeInterval, JordanPrimeCycle |
| [#143](https://github.com/porarrirr/yamamura-conjecture/pull/143) | `4e75dae8d30a3fc0026882dd989221b5ca18fc45` | LongPrimeLocalDegree |
| [#227](https://github.com/porarrirr/yamamura-conjecture/pull/227) | `9ec26e4bb815c99b0870e4b340867b61080aa523` | DyadicDiscriminantMod8 |
| [#92](https://github.com/porarrirr/yamamura-conjecture/pull/92) | `dec0ed4cfd15e47d288752dcbb9e5fc1da4546eb` | SecondBandNorm, SecondBandCoefficients |
| [#203](https://github.com/porarrirr/yamamura-conjecture/pull/203) | `16efe3d087569a94fc3e790e247c5ee931f51b41` | BandResultants |

## 残る命題

奇数 $m\ge1\,284\,239$ で $m^2$ が第3四分位にあり、全ての素数 $p\ge5$ と
$e\ge1$ について $2p^e\le m^2<3p^e$ なら $3(2^{m^2}+1)$ が法 $p$ で平方
（零を含む）になると仮定し、$D_{m^2}$ の非平方性を示すこと。
この条件を満たす $m$ の存在は主張していない。

固定された有限個の素数を繰り返し使うだけではこの命題は解けない。
それらの $p-1$ と $2$ の最小公倍数を $M$ とし、$m\equiv1\pmod M$ と取る。
そのような $m$ は十分大きな各第3四分位に存在する。根の区間の長さは
$(\sqrt7-\sqrt6)2^{k/2}$ で無限に増大するからである。
各指定素数では $3(2^{m^2}+1)\equiv9\pmod p$ となる。
この障害は有限個の第2帯域の判定に限られ、他の素数や帯域を排除しない。
