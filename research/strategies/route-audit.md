# 全次数への帰着案（#223・#250）と小次数の検証

[研究案内](../README.md) の #872 に関する別案。現行の [#252 の Lean 定理](../../Yamamura/Research/EffectiveGrhNonsquare.lean) は
53,667 を境に有限部分と解析部分を分ける。ここで扱う #223・#250 の構成は 131,072 を境にし、評価の定数も異なる。
2026-12-13 時点でこの別案と #796 の接続は紙上の候補である。

$D_n=\operatorname{disc}(F_n)$、
$G(n)$ を [固定目標](../../Yamamura/Target.lean) の次数 $n$ における群同型の存在とする。

## 結論と依存関係

次の四つが揃えば全正整数で $G(n)$ が従う。第2・第3項はこの経路で使う十分条件である。

1. $1\le n\le7$ で $G(n)$。特に $4\le n\le7$ の有限体計算と実際のガロア作用を Lean で結ぶ。
2. 下記の有理数体の素数冪和の評価 $A$。
3. 下記の二次指標付き素数冪和の評価 $B$。
4. [残余集合](../README.md#残余集合の定義) の全ての $m$ で $D_{m^2}$ が有理数の平方でないという命題 $C$。

**接続の証明。** [#250 の付録](https://github.com/porarrirr/yamamura-conjecture/blob/9433882561a1ce327cf8e9e9d10279b20044d177/research/strategies/odd-square-band-two-kernel-prefix.md)
の最終定理 `yamamura_ge_eight_of_named_obligations` は $A,B$ と `HardOddSquares` から
$n\ge8$ の $G(n)$ を導く。最後の仮定は奇数 $s>6001$ で $s^2$ が第3四分位にある場合の
$D_{s^2}$ の非平方性。[#796 の定理](https://github.com/porarrirr/yamamura-conjecture/blob/4fafec407a57c49a87e9e27fb822d365e5db8242/Yamamura/Research/OddSquareReduction.lean)
`nonsquare_iff_residual` の逆向きに $C$ を渡すと奇数 $s\ge3$ 全体を得るので、制限すればこの仮定を満たす。
残りは第1項で尽くす。この接続では第3四分位の定義同士を変換する必要もない。

## 非平方次数と偶平方次数

[#223 の定義](https://github.com/porarrirr/yamamura-conjecture/blob/0b0da0b20e39172613108e07e35e0c6069467a98/Yamamura/Research/EffectiveQuadraticConsumer.lean)
に従い $\psi(x)=\sum_{1\le k\le x}\Lambda(k)$、
$\psi_d(x)=\sum_{1\le k\le x}(1+(\frac{k}{d}))\Lambda(k)$ とする。
括弧は Jacobi 記号で、$k=2$ でも分母は $d$。両評価は全実数 $x\ge100$ で課す。

$$
A:\quad |\psi(x)-x|\le\sqrt{x}(\log x)^2/24,
$$
$$
B:\quad |\psi_d(x)-x|\le\sqrt{x}
\left[\left(\frac{\log x}{6}+2\right)\log d+\frac{(\log x)^2}{12}+4\right].
$$

ここで $B$ は平方因子を持たない全整数 $d>1,\ d\equiv1\bmod4$ が対象。
`RationalEstimate` と `QuadraticEstimate` は定理の引数として残る。

* [#250](https://github.com/porarrirr/yamamura-conjecture/pull/250) の付録では $8\le n<131072$ は無条件。
  $n\ge131072$ で $n\not\equiv1\bmod4$（偶平方を含む）や奇素数は
  [#124](https://github.com/porarrirr/yamamura-conjecture/pull/124) の判別式の結果を使う。
* 残る非平方の合成数 $n\equiv1\bmod4$ では $A,B$ から $n/2<p<n$ かつ
  $(\frac np)=-1$ となる素数を得る。これが判別式の非平方性を与える。
  $n\ge12$ での群への接続は付録の `yamamura_large_of_nonsquare` を使う。
  この素数の存在を直接示せれば $A,B$ を経由する必要はない。
  [#298](https://github.com/porarrirr/yamamura-conjecture/pull/298) は RH・Dirichlet GRH を仮定する別案。

## 奇平方次数

対象は [OddSquareReduction.lean](../../Yamamura/Research/OddSquareReduction.lean) の `Residual` で定める。
`symmetric_iff_residual` により奇数 $m\ge3$ 全体の $G(m^2)$ からも $C$ が従う。
[全導手積からの帰着](../../Yamamura/Research/OddSquareConductor.lean) は $C$ を得る一つの十分条件を与える。
ここでは、$p\mid m$ を含めて [判定条件](../../Yamamura/Research/OddSquareCriterion.lean) の素数 $p$ に上限を置かない。

## 小次数と検証範囲

[#106](https://github.com/porarrirr/yamamura-conjecture/blob/e181c43eeee89d9cefc434091d44575d518e43f6/Yamamura/Research/ComplexConjugation.lean)
に $n=1,2,3$ の宣言がある。[#147](https://github.com/porarrirr/yamamura-conjecture/pull/147)
では $4\le n\le11$ の各次数で、巡回型 $(n)$、$(1,n-1)$、長さ2の巡回が一つで他は奇数長となる
三つの還元を与える。最初の二つから二重推移性、最後の奇数冪から互換を得るので、
これらの型が実際の群にあれば全互換が揃う。ここで必要な次数は $4,5,6,7$。

Git 2.55.0、Python 3.14.5 で次を再実行し、全24件の平方因子のない還元と因子次数の一致を確認した。
この検査範囲は有限体上の計算までで、Frobenius による持ち上げは別の証明義務である。

~~~sh
git fetch origin tag research-snapshot-20261213
git show 839a34f29dde67dbd65767d83257a40defe73a8f:Yamamura/Research/check_small_degree_frobenius.py | python3 -
~~~

この別案を採用する場合は #250 の一時構成を復元し、#796 の `OddSquareReduction` を読み込んで
$C\Rightarrow$ `HardOddSquares` を検査すること。共通のガロア群関連4モジュールと
`DyadicDiscriminantMod8.lean` は #250 の固定 blob と #796 で一致する。
#250 付録の定理は同 PR の通常ビルドに含まれないため、個別 CI の成功だけでは接続を確認できない。

## 素数平方で残る問題の切り分け

[二層の議論](fixed-prime-pair-removal.md) は素数根を対象とする。合成数根では全導手の積を扱う必要がある。

[ResidualParity.lean](../../Yamamura/Research/ResidualParity.lean) の
`residual_criterion` は、正整数 $a,b,r,s$ に対し $a^2r\,b^2s$ が非平方であることと、
$r/\gcd(r,s)$ または $s/\gcd(r,s)$ に奇付値が存在することの同値性を示す。
#868 のノルム分解を代入する箇所は紙上の接続であり、Lean 宣言の入力は任意の正整数である。

* [調和係数の重複度評価](harmonic-coefficient-structure.md) は $p>q^2$ で多数の根が消える場合に制限を与える。
* [二層の同時消滅](simultaneous-norm-contact.md) は完全分解する素数で一根ずつ消える場合を扱う。
  積の付値が偶数でも単元部分から局所非平方が分かれば、積が有理数の平方である可能性を排除できる。
  この場合、上の Lean 定理が保証する奇付値の素数は、検査した素数とは別に存在する。

次に必要なのは、残余条件を満たす素数 $q$ ごとに、実際の定数項 1 で使える素数を一つ保証すること。
どちらの評価もその存在を含意しない。

## 過去の検証範囲

[初版](https://github.com/porarrirr/yamamura-conjecture/tree/3b51f8961ccd9e1b3933f5d208d590b6379fa5a2)では Lean / Mathlib 4.36.0 で
`python3 scripts/verify.py --report .lake/contact-audit.json` が成功。
所要 253.99 秒、最大常駐 2,225,799,168 bytes、ResidualParity の直接 import は 2、推移的 import は 2703。
監査対象はこの整数の補題と固定目標である。#250 と #796 の統合や紙上の不等式は含まない。
