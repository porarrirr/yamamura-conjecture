# 山村予想の研究案内

[固定目標](../Yamamura/Target.lean) · [検証状況](../STATUS.md) · [親 Issue](https://github.com/porarrirr/yamamura-conjecture/issues/1) · [文献](literature.md) · [保存資料](archive/README.md)

## 現在の研究方針

**新しい数学の対象は奇平方次数の残余集合です。** 素数根は #870、合成数根は #871 で扱います。
[STATUS の「経路未選定」](../STATUS.md) は、全次数での最終証明に使う経路を親 Issue でまだ採用していないという意味です。
非平方次数・偶平方次数・小次数は既存結果を接続する #872 に集約しています。

## 残余集合の定義

[OddSquareReduction.lean](../Yamamura/Research/OddSquareReduction.lean) の
`symmetric_iff_residual` は、奇数 $m\ge3$ 全体で次数 $m^2$ のガロア群が対称群になることを、
次を全て満たす $m$ での判別式の非平方性と同値にする。

1. $m$ は奇数で $m\ge1\,284\,239$。
2. $M$ を $m^2$ 以下最大の 2 冪として $3M/2\le m^2<7M/4$。
3. 全ての素数 $p\ge5$ と $e\ge1$ について、$2p^e\le m^2<3p^e$ なら
   $3(2^{m^2}+1)$ は法 $p$ で平方（零を含む）。

この集合が空かどうかは仮定しない。[奇平方の証明と有限検証](strategies/odd-square-galois-bridge.md) に範囲と根拠がある。

上の定義を満たす根には、さらに **$m\ge22\,592\,555\,198\,148\,962\,257$** が必要になる。
[OddSquareConsecutive.lean](../Yamamura/Research/OddSquareConsecutive.lean) の
`residual_lower_bound` と `symmetric_iff_tail` がこの下限と残る同値命題を与える。
[連続する88区間の証明](strategies/consecutive-odd-squares.md) は素数根・合成数根ともに適用できる。

## 課題別の入口

| 課題と証明グラフの項目 | 次に示すこと | 手掛かり |
| --- | --- | --- |
| [#870 素数根](https://github.com/porarrirr/yamamura-conjecture/issues/870) `odd-prime-witness` | 導手 $q,q^2$ で一根ずつ消える場合を含め、定数項 1 の相殺を排除する | [内部対](strategies/fixed-prime-pair-removal.md)・[係数による制限](strategies/harmonic-coefficient-structure.md)・[同時消滅](strategies/simultaneous-norm-contact.md) |
| [#871 合成数根](https://github.com/porarrirr/yamamura-conjecture/issues/871) `odd-composite-witness` | 素数冪も含めて全導手を掛けた後の平方類を制御する | [整数ノルム](strategies/actual-cyclotomic-resultant-integral-norm.md)・[全導手積の定理](../Yamamura/Research/TruncatedLogConductorProduct.lean) |
| [#872 統合](https://github.com/porarrirr/yamamura-conjecture/issues/872) `explicit-estimates` ほか | 非平方次数の既存結果、偶平方、小次数を固定目標に接続する | [現行の条件付き定理](../Yamamura/Research/EffectiveGrhNonsquare.lean)・[小次数と別案](strategies/route-audit.md) |

## 奇平方で共通の十分条件

[OddSquareConductor.lean](../Yamamura/Research/OddSquareConductor.lean) は二つの研究課題に共通の**十分条件**を与える。
$A_n=\operatorname{lcm}(1,\dots,n)F_n$、$n=m^2$ として、各残余根で
$$
\prod_{d\mid n,\ d>1}\operatorname{Res}(\Phi_d,A_n)
$$
の絶対値に奇付値の素数が存在すればよい。`ResidualWitness` がこの未解決の仮定で、
`symmetric_of_conductor_witness` は仮定から奇平方全体への接続を証明する。
一因子だけの奇付値では他の因子と相殺し得る。[符号だけに頼る方法の反例](failures/fixed-prime-signs-only.md) も参照。

## 非平方次数の接続

[現行の #252 の帰着](strategies/effective-grh-nonsquare-complete.md) は `SchoenfeldPsiBound` と
`GrenieMolteniQuadBound` を仮定します。外部の Dirichlet GRH の形式化から、この二つの評価を得る接続が残っています。
[別案 #223・#250](strategies/route-audit.md) は異なる評価と範囲を使う紙上の候補です。二経路の仮定を混ぜずに扱います。

## 資料の使い分け

- [Lean モジュール案内](../Yamamura/Research/README.md) で証明済みの補題とその利用先を探す。
- [証明グラフ](proof_graph.json) を更新したら `python3 scripts/generate_status.py` で検証状況を再生成する。
- 新しい実験の前に [既知の障害](failures/README.md) と [保存した PR の索引](archive/README.md) をキーワードで検索する。保存時の CI や作業手順は当時のコミットに限って読む。
