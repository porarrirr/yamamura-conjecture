# #872: C² 級の明示公式を経由する条件付き接続

前段の三角形関数そのものは頂点で微分できない。この別案では台が
$[-1/3,1/3]$ で、原点での値が $1/3$ の三次スプライン $f$ を使う。
$\int f(x)e^{zx}\,dx$ を $F(z)$ とおくと、Lean で検証した恒等式は

$$
z^4 F(z)=108\,(e^{z/6}+e^{-z/6}-2)^2.
$$

従って $F(iy)\ge0$、$1/12\le F(1/2)\le1/4$。
$t=\log n-1/3$ として $f(x-t)+f(x+t)$ と $f$ の零点和を比較する。
零点が臨界線上なら、前者の絶対値は後者の 2 倍以下。
実空間のガンマ項は $f$ に対して 2 以下。移動した項は
導手 1 と導手 $d$ の明示公式を引いたときに消える。

$M(d,n)$ を #321 の三角形重みの和とすると、$f(x)\le(9/8)\max(0,1/3-|x|)$
を介して
$$
(5/36)\sqrt n-9-(2/3)\log n\le (9/8)M(d,n).
$$
全ての第1帯域素数で指標が 1 なら $M(d,n)\le\log n$ なので、
$n\ge48,400$ では矛盾する。この境界は #252 の有限検査の上限より小さい。

## 複素表示からの変換（Lean 4.36.0 で検証）

[GaussDigamma.lean](../../Yamamura/Research/GaussDigamma.lean) では、
$s=1/4+ir/2$ に対し
$$
\Re\psi(s)=-\gamma+\int_0^\infty
  \frac{e^{-v}-e^{-v/4}\cos(rv/2)}{1-e^{-v}}\,dv
$$
を証明した。$\mathrm{B}(1,t)-\mathrm{B}(s,t)$ を
$(1-\Gamma(s)\Gamma(1+t)/\Gamma(s+t))/t$ と書き、右側では $t\to 0^+$
で微分、左側では $x=e^{-v}$ の置換後に優収束を適用する。
被積分関数の絶対値の上界は
$2\sqrt{1+|r|}(\sqrt{v}+1/\sqrt{v})e^{-v/4}$。

[WeilFourier.lean](../../Yamamura/Research/WeilFourier.lean) では
$\widehat f(r)=\int f(x)e^{irx}dx$ に対して
$\sqrt{1+|r|}\,|\widehat f(r)|$ の可積分性を示した。二階微分との
変換則から得られる無限遠での上界は $O(|r|^{-3/2})$。
この評価と上記の上界で、二変数の絶対可積分性が従う。
[WeilArch.lean](../../Yamamura/Research/WeilArch.lean) では Fubini と
余弦変換の反転により、任意の実数値の偶なコンパクト台 C² 級関数に対する

$$
\Re\left(\frac1{2\pi}\int_{\mathbb R}
\widehat f(r)(\Re\psi(1/4+ir/2)+c)\,dr\right)
= c f(0)+\operatorname{archTerm}(f)
$$

を **追加仮定なし** で証明した。$v=0$ でそれぞれ発散する二項は
分離せず、$v$ に関する積分より先に $r$ に関する積分を計算した。

[WeilNormalization.lean](../../Yamamura/Research/WeilNormalization.lean)
では実際の $L$ 関数について臨界帯内の零点集合の添字を移し、解析的
重複度、法 1 と ζ の同一視、極・素数項、実部の和を処理した。
`WeilNormalization.compactWeil` はこの変換と無限素点の等式を使う。
`CubicTest.CompactWeil` 自体の無条件証明ではない。

## 正確な未解決部分

`WeilNormalization.conjecture_of_complex_and_conductor` が取る**引数**は次の四つ。

1. `QuadraticCharacters.ZerosOnLine`。#258 の外部定理に合わせた命題。
   このブランチから外部証明はインポートしていない。
2. `WeilNormalization.ZetaIdentity`。まず、ζ の複素明示公式と級数の絶対収束を
   `ComplexIdentity riemannZeta zetaRhs` の型で供給する。
   外部候補は [EF_lit_zetaZeroConfig](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/WeilEF/Main.lean)。
3. `WeilNormalization.PrimitiveIdentity`。法 $d>1$ の原始指標に対する同様の
   [EF_lit_chi_L](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/ThmE/MainChi.lean)。
   二つの外部候補はいずれも Lean 4.33.0-rc2 用。命題の式を転記しただけで、
   外部証明の 4.36.0 への移植・型の照合・独立検証は済んでいない。
4. `OddSquare.ResidualWitness`。実際の全導手積における奇付値の存在。
   上記の解析補題だけでは供給できない。

最初の三つのみを仮定すると、`WeilNormalization.conjecture_iff_odd` により
固定目標は残る奇平方次数の判別式の非平方性と同値。#252 の二つの
非平滑な評価をこの別案では仮定しない。最終定理や選択経路は変更していない。

```sh
lake build Yamamura.Research.WeilArch
for M in CubicTest CubicTransform CubicBound CubicWeil CubicReduction \
         GaussDigamma WeilNormalization WeilFourier WeilArch; do
  lake env leanchecker --verbose Yamamura.Research.$M
done
python3 scripts/verify.py
```
