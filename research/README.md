# 山村予想の研究案内

[固定目標](../Yamamura/Target.lean) · [検証状況](../STATUS.md) · [親 Issue](https://github.com/porarrirr/yamamura-conjecture/issues/1) · [文献](literature.md) · [保存資料](archive/README.md)

## 最初に読むもの

**新しい数学の中心は奇平方次数の残余集合。** [OddSquareReduction.lean](../Yamamura/Research/OddSquareReduction.lean) の
`symmetric_iff_residual` は、奇数 $m\ge3$ 全体で次数 $m^2$ のガロア群が対称群になることを、
次を全て満たす $m$ での判別式の非平方性と同値にする。

1. $m$ は奇数で $m\ge1\,284\,239$。
2. $M$ を $m^2$ 以下最大の 2 冪として $3M/2\le m^2<7M/4$。
3. 全ての素数 $p\ge5$ と $e\ge1$ について、$2p^e\le m^2<3p^e$ なら
   $3(2^{m^2}+1)$ は法 $p$ で平方（零を含む）。

この集合が空かどうかは仮定しない。[奇平方の証明と有限検証](strategies/odd-square-galois-bridge.md) に範囲と根拠がある。

## 未解決の課題

| 課題 | 次に示すこと | 手掛かり |
| --- | --- | --- |
| [#870 素数根](https://github.com/porarrirr/yamamura-conjecture/issues/870) | 導手 $q,q^2$ で一根ずつ消える場合を含め、定数項 1 の相殺を排除する | [内部対](strategies/fixed-prime-pair-removal.md)・[係数による制限](strategies/harmonic-coefficient-structure.md)・[同時消滅](strategies/simultaneous-norm-contact.md) |
| [#871 合成数根](https://github.com/porarrirr/yamamura-conjecture/issues/871) | 素数冪も含めて全導手を掛けた後の平方類を制御する | [整数ノルム](strategies/actual-cyclotomic-resultant-integral-norm.md)・[導手間の相殺](prs/norms.md) |
| [#872 統合](https://github.com/porarrirr/yamamura-conjecture/issues/872) | 非平方次数の既存結果、偶平方、小次数を固定目標に接続する | [経路監査](strategies/route-audit.md)・[解析的評価](strategies/effective-grh-nonsquare-complete.md) |

[OddSquareConductor.lean](../Yamamura/Research/OddSquareConductor.lean) は二つの研究課題に共通の**十分条件**を与える。
$A_n=\operatorname{lcm}(1,\dots,n)F_n$、$n=m^2$ として、各残余根で
$$
\prod_{d\mid n,\ d>1}\operatorname{Res}(\Phi_d,A_n)
$$
の絶対値に奇付値の素数が存在すればよい。`ResidualWitness` がこの未解決の仮定で、
`symmetric_of_conductor_witness` は仮定から奇平方全体への接続を証明する。
一因子だけの奇付値では他の因子と相殺し得る。[符号だけに頼る方法の反例](failures/fixed-prime-signs-only.md) も参照。

## 研究を再開するとき

まず [Lean モジュール案内](../Yamamura/Research/README.md) と [障害の索引](archive/failures.md) を確認する。
[過去の867件の索引](archive/README.md) では PR 番号、主題、ファイル重複、検証履歴から探せる。
継続中の課題は該当 Issue に集約する。ルートの正式採用は親 Issue で行い、[証明グラフ](proof_graph.json) の
`target` はそれまで未選定のままとする。
