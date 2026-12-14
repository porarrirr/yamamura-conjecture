# OpenAI の算術テンソル幾何を山村予想に使うには

[研究案内](README.md) · [検証状況](../STATUS.md) · [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
· [合同代替の最適価格](failures/adelic-pairing-transfer.md) · [巨大な完全分解素数だけの平方模型](failures/fully-split-square-model.md)

この手法で山村予想に近づくには、平方と仮定すると**どの局所計算がどれだけ安くなり、
同じ計算を大域的に行うと何が高くつくのか**を数式にする必要がある。
今回、子の番号を複数の因子で共有する構成で、この差を任意の素数冪精度で計算した。
消滅点は読み取れるが、節約を全部足しても既存の価格移送を使って矛盾を出すには足りない。
もう一つの障害として、射影後の合同と大きなノルムを満たしてなお平方になる整数多項式を構成した。
実際の調和係数で奇付値を一様に得る問題は残る。

## 1. どの情報を残したいか

[固定目標](../Yamamura/Target.lean) は $F_n=1+\sum_{j=1}^n X^j/j$ のガロア群が全次数で対称群になること。
ここでは [Residual](../Yamamura/Research/OddSquareReduction.lean) を満たす素数 $q$、
$n=q^2$、$L=\operatorname{lcm}(1,\ldots,n)$、$A=LF_n$ を扱う。原始 $q^2$ 乗根 $y$ を子、
$x=y^q$ を親と呼ぶ。$d=q,q^2$ で
$$
 R_d=\operatorname{Res}(\Phi_d,A)=\prod_{\operatorname{ord}(z)=d}A(z)>0 .
$$
[全導手積の定理](../Yamamura/Research/TruncatedLogConductorProduct.lean)によれば、
$R_qR_{q^2}$ に奇付値の有理素数があればよい。
同じ素数で二つの深さ 1 が足されると 2 になる。一つの場所で深さ 2 でも合計は同じ。
さらに下層の奇付値が上層の奇付値を消せる。局所的に読む量を決める前に、この三つを区別したい。

[**#897 の紙上の下界**](https://github.com/porarrirr/yamamura-conjecture/blob/7976cf259c6cfd41d958361c323be35058cc4b31/research/strategies/fully-split-surplus.md)
では各層で共役な素点との重なりを引いたノルムを $E_d$、$p\equiv1\bmod n$ の部分を星印で書き、
$$
 U=\frac{(E_n)_*}{\gcd((E_n)_*,(E_q)_*)},\qquad B=2^{\omega(q-1)-1}
$$
と置く。$R_qR_n$ が平方なら $U$ も平方である。
第一帯域 $n/2<p<n$ では法 $p$ で $A=(L/p)X^p$。
共役差などの群環作用で非完全分解部分を取り除き、この合同から作る非零な差の分母を
積公式で下から押さえる。例えば射影後の元を $\alpha$ として
$\alpha^2-\sigma_2\alpha$ は第一帯域すべてで消える。複素絶対値が 2 以下であり、
分母は $\alpha$ の分母二個とその共役一個で払える。§5 はこの方法で
$\liminf B\log U/n^2\ge1/6$、$q-1$ が 5 以上の素因数を持つ部分族で $1/4$ を得る。
ここで下から評価したのは深さを重複して数える量である。

[**#899 の紙上の判定**](https://github.com/porarrirr/yamamura-conjecture/pull/899)
では、既知の $p>q$ での奇付値を他の素因数から分離するには一次の
$D=\operatorname{Res}(\Phi_q,1+8uX)$ を選べる。二次相互法則と CRT が鍵になる。
「一次」は $X$ の次数で、$u$ が小さい保証はない。
また #897 の奇数位数 $\ell$ の差分 $1-\sigma_\ell$ は、$\ell$ 個の場所の軌道全体の指示関数を
消してしまう。個数が奇数だから、この差分から元の有理付値の奇偶を一般には復元できない。
#899 はこの点で 2 冪次数の共通部分体を使う。

## 2. 共有する添字に値段を付ける

原典は [Arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L125-L285)
と [Adelic comparison for tensors and Hodge filtrations](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L305-L433)。
以下は OpenAI/math の `0a7d702ba75db81ba09de7600adeefcd637588c1` を読むための案内である。
前者では通常二進対数、本稿の価格・Lean の `Real.log` は自然対数を使う。

**配置と制限。** テンソルは多次元の係数配列で、各添字を補助平面上の点に置く。
同じ点の添字はまとめて一つの線形写像で処理でき、異なる点では別々にしか処理できない。
この操作を制限と呼ぶ。[Layout と Res](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L167-L182)
はどの添字をどの点で見分けられるかを同値関係で表す。
二つのテンソルを互いに制限できれば、制限で増えない量は両者で一致する。

**共有添字。** $S$ にあるすべての点で同じラベルを使うテンソルは
$$
 D_S(r)=\sum_{i=1}^r\bigotimes_{s\in S}e_i,\qquad H(D_S(r))=W(S)\log r .
$$
平面での幅 $W$ は凸包の周長の半分。線分なら長さ、単点なら 0。
長さ 1 の線分の両端で同じビットを使う価格は $\log 2$。
正三角形の残る頂点にも同じビットを配ると $\tfrac32\log 2$ になる。
どこか一辺を切り離した行列の階数はどの場合も 2 で、この違いを測るには配置が効く。
独立なテンソルを掛けると価格は足し算になる。すべての点でラベルのブロックが分離した直和は
$w\log\sum_i\exp(h_i/w)$ で合成する。$w=0$ の場合は最大値とする。
同じ座標に重ねて加えた一般の和に直和の等号は使えない。

**原論文の二種類の誤差。** 共有添字の積 $Y$ に対して
$Y=Z+G+E$、$Z$ の成分は $2^{-b}\mathbb Z$、$G$ は $2^a\mathbb Z$、
$E$ は相対 Frobenius ノルムが小さいとする。
[切断による階数評価](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L510)
は、よい単位行列ブロックを選び、小行列式を整除性で下から、特異値で上から押さえる。
平面の二誤差定理では配置全体を扱う。$Y$ の冪で $b/a\to0$ かつ相対誤差が 0 に向かうと、
近似 $Z$ の一コピー当たりのスペクトル上限価格は漸近的に $Y$ の共有価格を下回れない。
[有限素点での別の移送定理](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6207-L6239)
には精度比の成長、指定埋め込み、正の重みを持つ素点集合、パラメータ上の近似証明書などがある。
山村の巨大素因数が一つ見つかるだけではそれらの仮定は得られない。

## 3. アデール比較の内容

全虚数体 $K$、重み $n_v=[K_v:\mathbb Q_{v_0}]/[K:\mathbb Q]$、
通常の絶対値を延長した正規化を使う。$F_v(T)$ は無限素点で成分のユークリッドノルム、
有限素点で最大ノルム。幾何学的価格 $H$ は非零スカラー倍に不変。
$\lambda>0$ を決めると、論文の比較定理は各場所で局所価格 $P_v$ の**分布**を与え、
非零な大域テンソル $T$ に
$$
 P_v(T)\le H(T)+\lambda\log F_v(T),\qquad
 \sum_v n_v\big(\mathbb E P_v(T)-H(T)\big)\ge0
$$
を保証する。従って第一式の余りの加重平均は $\lambda$ 倍の対数高さ以下。
局所価格は作用素ノルムが 1 以下の点別写像で増えず、スカラーには $\lambda\log|c|_v$ を返す。
直和の幅は有限素点で $W$、無限素点で $W+\lambda/2$。

例えば距離 1 の二点で $\operatorname{diag}(1,p^m)$ の大域価格は $\log2$、
$p$ での価格は $\log(1+p^{-m\lambda})$。深さは識別できる。
ただし正則行列だけの比較は、各場所の特異値（有限では基本因子）への相加相乗平均で
行列式の絶対値を取り出し、積公式を使えば既に従う。
$P_v$ の和を評価するだけで整数の奇偶が決まるわけではない。

**証明の要点。** [高さ補題](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L836-L879)
は無限素点、2 の上、非整な場所を含む有限集合で、$T^{\otimes m}=E_v+Z_v$ と分ける場合を扱う。
すべての $H(Z_v)$ が $m(H(T)-\delta)$ 以下で、$\log F_v(E_v)\le ma_v$ かつ
$\sum n_va_v<0$ になることは十分大きい $m$ で不可能。
共通の単数倍で誤差を均し、複製した配列を正方形に並べ、比較写像を拡大体へ持ち上げ、
体のトレースを取る。[証明の概観](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L474-L503)
と[局所価格の同時選択](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1655-L1686)
が入口になる。本稿はこの論文のテンソル比較部分を使い、後半の Hodge 構造に関する応用を仮定しない。

## 4. 外部 Lean で仮定を確認する順序

以下は外部コードの宣言を読んだ結果。山村側のビルドでは外部プロジェクトを再検証していない。

1. [HeightPrice.Spec](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/HeightPrice/Spec.lean#L24-L38)
   の `Menu` は、$0<\zeta\le1$、$\zeta h\ge16$、
   $\log|X|\le\zeta h/8$、成分上限 $\exp(10h)$（有限では整）、
   誤差の対数上限が `Gauge.Light` で平均 $\le-\zeta h/2$、
   各場所で価格 $\le b$ の大域テンソルによる近似を要求する。
   結論は価格 $\le b+300(W+1)/\zeta$。
   [Close](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/HeightPrice/Close.lean#L54-L72)
   で同じ価格に `ProductFormulaAt` も得る。[Residue](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Residue.lean#L28-L45)
   から整テンソルの剰余体への還元で下界を出せる。今回の核心はこの最後の性質。
2. [Effective.Price.transfer](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Price/Transfer.lean#L129-L180)
   は非零の整配列 $T$、有限の成分集合 $X$、非空の点集合、$c>0$、
   $A_0\ge16+8\log|X|$、全無限素点で成分上限 $\exp(4A_0)$ を使う。
   異なる有理素数が $10A_0(1+300(W+1)/c)$ 個以上あり、各 $p$ で整代替 $V_p$ が
   全成分で法 $pO_K$ の合同を満たすと、少なくとも一つで
   $H_{\rm real}(T)\le H_{\rm real}(V_p)+c$。`real` は零に便宜上 0 を割り当てる。
   粗い評価で素数の積に対する誤差を使い、テンソル冪で固定費を分散する。
   $p$ の上の一素点での合同と、法 $pO_K$ の合同は区別する。
3. [Obstruction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Price/Obstruction.lean)
   は命題の定義で、[RepeatedTarget](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Price/RepeatedTarget.lean#L114-L172)
   に証明がある。[Cost.Data](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Cost/Data.lean)
   は非特異な整数輸送行列、成分上限、偶数サイズのファイバーを持つマスクなどを含む。
   [Controlled](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Controlled.lean)
   と [Saves](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Probes.lean#L29-L72)
   は、指定高さと行列サイズ、各素点で選べるプローブの対数上限の負の平均、プローブの合同を課す。
   さらに $\log|D|\le H_{\rm param}^3$、輸送行列の還元の一致、全ラベル列での復号可能性が要る。
   価格の増分を代替後も半分以上残し、それを繰り返すと価格の許容範囲を超えるのが証明の仕組み。
   $U$ が平方という仮定からこのデータを構成する橋はない。

## 5. 山村側で何が確認できたか

| 段階 | 結論 | 限界 |
| --- | --- | --- |
| [#903](https://github.com/porarrirr/yamamura-conjecture/pull/903)・このリポジトリの Lean | [ContactShear.invariant](https://github.com/porarrirr/yamamura-conjecture/blob/7c12a35fdcd95a64bdbac136c041daa0c4b8450b/Yamamura/Research/ContactShear.lean) は $(1,A(x),A(y))$ の二値を独立に平行移動しても制限単調量が変わらないと証明 | 複製していない三添字の構成が対象 |
| 同じく Lean | [MarkedContact.prime_symmetric_of_marks](https://github.com/porarrirr/yamamura-conjecture/blob/7c12a35fdcd95a64bdbac136c041daa0c4b8450b/Yamamura/Research/MarkedContact.lean) は非零平方 $de$、$R_q\equiv du\bmod dm$、$R_n\equiv ev\bmod em$、$uv$ が法 $m$ で非平方なら対称群を与える | 合同の存在は仮定 |
| #903 の紙上部分 | [子の差のイデアル](https://github.com/porarrirr/yamamura-conjecture/blob/7c12a35fdcd95a64bdbac136c041daa0c4b8450b/research/strategies/prime-power-contact-spread.md)と[行の簡約](https://github.com/porarrirr/yamamura-conjecture/blob/7c12a35fdcd95a64bdbac136c041daa0c4b8450b/research/failures/contact-shear.md)により、非分岐点では値の座標を固定しても子の線形混合で上層情報が消える | 無限素点で同じノルム制御は主張しない |
| 今回の紙上結果 | [複製した子の最適価格](failures/adelic-pairing-transfer.md)は消滅点の個数や親別分布を保持し、任意の形の合同代替にも下界を与える | 素数の個数と節約量を同時に大きくできない |
| 今回の紙上結果 | [平方模型](failures/fully-split-square-model.md)では $U$ の支持をすべて $\exp(n^{1/4})$ より上に押し出せる | 本物の次数、両端、すべての停留条件を同時には保てない |

**今回の計算を使うには。** 親 $x$ の子の数を $m_x$、法 $P^e$ で非零の子の数を $r_x(e)$ とする。
親を含む全点の幅を $W$、子を複製する点の幅を $w$ とする。
代替の最低価格は $W\log\sum_x r_x(e)^{w/W}$ である。
残る行だけ取り出して係数で割ると合同誤差はまだ $P$ に入り、剰余体上では共有添字が復元できる。
この操作により対角形を保たない代替も扱える。
法 $p^{a_p}$ で一様に $c$ 以上節約する素数については、係数の対数上限 $h$ に対し
$\sum a_p\log p\le h(1+W/c)$。$h=4A_0$ では既存の `transfer` の必要数に届かない。
この形のテンソル冪を取っても同じ計算が通る。

**算術側の検査。** 模型では $b(X)^2$ と $b(X)b(X^{1+q})$ の二種類を使う。
前者は一点の深い反復、後者は同じ親にある別々の場所の対で平方になる。
実際の $A'=LG$ なら $p>n$ の消滅点では $A''$ が単元になる。
次数 $n$ の模型はその点で非停留に選べるが、次数を緩めると任意の固定階数まで本物の微分を再現できる。
また実際の二進単元の共役には下層を除いて $(q-1)^2/2$ 次元の情報がある。
この情報で上層の明示的平方表示は排除できても、対型は同じ親の値の比を任意の固定二進精度まで再現できる。

## 6. 引き継ぐ課題

最初の目標は、各残余素数根に対し、実際の係数で
$(v_p(E_n)-v_p(E_q))_+$ が奇数となる完全分解素数 $p$ の存在を示すこと。
これは #870 の十分条件の一つである。$\log\operatorname{rad}U>\tfrac12\log U$ はさらに強い十分条件。
別経路として #903 の単元合同を直接得てもよい。

次の構成では、次数 $n$ によって結び付く異なる根の微分値や係数をどの点で共有し、
どの線形変換を許すかを明記したい。根別に $A''$ を加えるだけだと各行に単元が入り、節約が消える。
新しい価格移送を提案するときは、まず二種類の平方模型で同じ代替が作れてしまうか、
次に全ラベル列で何を復号できるか、最後に高さと必要な素数の個数を同じパラメータで比較する。

専用検算は `python3 Yamamura/Research/check_adelic_pairing.py`。
[検査範囲と結果](failures/adelic-pairing-transfer.md#検算) に対象を限定した。
既存の Lean の再検証は `python3 scripts/verify.py`。今回の二つの紙上証明はその検証対象に含まれない。
