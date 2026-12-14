# Lean モジュール案内

[研究課題](../../research/README.md) · [固定目標](../Target.lean) · [検証状況](../../STATUS.md)

まず [TruncatedLogBasic](TruncatedLogBasic.lean) で、係数・次数・最高次係数・微分の共通補題を確認する。
例えば `TruncatedLogBasic.natDegree_truncatedLog n` は $n=0$ も含む。個別モジュールの正次数版は既存の呼び出しとの互換性のために残している。

| 分野 | 入口と用途 |
| --- | --- |
| 奇平方の全体 | [OddSquareConductor](OddSquareConductor.lean) で未証明の仮定と結論を確認し、[OddSquareReduction](OddSquareReduction.lean) で残余条件と同値定理を読む |
| ガロア群 | [OddSquareGalois](OddSquareGalois.lean) が [判別式](DiscriminantGaloisBridge.lean)、[局所次数](LongPrimeLocalDegree.lean)、[Jordan の議論](JordanPrimeCycle.lean) を利用 |
| 適用範囲 | [OddSquareCriterion](OddSquareCriterion.lean)、[2進判定](DyadicDiscriminantMod8.lean)、[第2帯域](SecondBandCoefficients.lean)、[有限証明書](OddSquareCheck.lean) |
| 導手とノルム | [TruncatedLogConductorProduct](TruncatedLogConductorProduct.lean) が全導手積と実際の判別式を結ぶ。[円分ノルム](CyclotomicResultantIntegralNorm.lean) と [非消滅](ActualBinaryResultant.lean) も参照 |
| 相殺 | [PairRemoval](PairRemoval.lean) と [ResidualParity](ResidualParity.lean) は整数演算などの補題。特定の素数の存在は未証明 |
| 二層の合同 | [MarkedContact](MarkedContact.lean) は各終結式の合同から対称群を導く。[ContactShear](ContactShear.lean) は [OpenAI 由来の制限](ContactLayout.lean) で定数移動が見えなくなることを証明。[適用範囲と反例](../../research/failures/contact-shear.md) |
| 非平方次数 | [EffectiveGrhNonsquare](EffectiveGrhNonsquare.lean) の末尾が明示的な二評価を消費。[有限部分](EffectiveGrhNonsquareFinite.lean) は独立 |

リポジトリ直下から、統合した定理と有限計算を個別に再現できる。最後のコマンドだけ SymPy 1.14.0 を使う。

```sh
lake build Yamamura.Research.OddSquareConductor
python3 Yamamura/Research/check_odd_square_windows.py
python3 Yamamura/Research/check_pair_removal.py
python3 Yamamura/Research/check_simultaneous_contact.py
python3 Yamamura/Research/check_contact_spread.py
python3 Yamamura/Research/check_harmonic_structure.py
```

`generate_odd_square_windows.py` は生成用。既存証明書の検査には `check_odd_square_windows.py` を使う。
