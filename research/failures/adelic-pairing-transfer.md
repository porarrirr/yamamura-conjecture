# 複製した子添字の合同代替コストと、価格移送で消費できる精度

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) の `odd-prime-witness` に対する紙上の障害。
[背景と仮定の案内](../openai-new-mathematics.md)・[独立な算術的反例模型](fully-split-square-model.md)。
以下の対数は自然対数。OpenAI/math の参照は `0a7d702ba75db81ba09de7600adeefcd637588c1` に固定する。

**検査する案。** 親を共有させ、子を少なくとも二箇所に複製して積の座標を固定する。
平方を仮定したとき、偶数深さや二点の同時消滅を使って合同な低価格のテンソルを作り、
[ABC の transfer](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Price/Transfer.lean#L129-L146)
で矛盾させる。これに対し、任意の合同代替の価格の最小値を全精度で計算し、
使える合同の総量が必要量に達しないことを示す。代替に元の形や積構造を課さなくても下界は成立する。
[三添字でのシアー](https://github.com/porarrirr/yamamura-conjecture/blob/7c12a35fdcd95a64bdbac136c041daa0c4b8450b/research/failures/contact-shear.md)と違い、今度は局所情報そのものが残る。

## 1. 使う価格の条件

数体 $K$ の一つの冷価格 $H$ を使う。非零スカラー倍で不変、局所線形写像で増えず、
テンソル積に加法的、各点でブロックが分かれた直和の価格は
$\operatorname{soft}_w(h_i)=w\log\sum_i\exp(h_i/w)$。$w$ はその点集合の幅。
零の価格は $-\infty$ とする。さらに各素イデアル $P$ で、整テンソルの還元に対し
$$
     H(V)\ \ge\ J_P(V\bmod P)                                      \tag{1}
$$
となる同じ幅の剰余体上の冷価格 $J_P$ を要求する。

これは任意の制限単調量の性質とは仮定しない。
[HeightPrice.exists_price](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/HeightPrice/Close.lean)
は [HasPrice](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/HeightPrice/Spec.lean)
の `Menu` と `ProductFormulaAt` を同じ $H$ に与える。
後者に [ProductFormulaAt.exists_reduction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Residue.lean#L28-L45)
を使うと (1) が出る。直和と共有添字の規則は
[Defs](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean)
と [Sum](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Sum.lean#L60-L123)。
以下はこのインターフェースからの紙上の演繹で、外部 Lean をこのリポジトリでビルドしたという主張はしない。

## 2. 任意の代替についての正確な価格

有限点集合 $S$ と部分集合 $C$ を取り、$C$ に相異なる二点以上を置く。
$W=W(S)$、$w=W(C)>0$、$\theta=w/W\in(0,1]$。
親 $x$ ごとに子の集合 $I_x$（大きさ $m_x>0$）を取り、次を置く。
$$
 T=\sum_x\sum_{j\in I_x} b_{xj}
 \left(\bigotimes_{s\in S\setminus C}e_x\right)
 \otimes\left(\bigotimes_{s\in C}e_{x,j}\right),\qquad
 b_{xj}\in O_K\setminus\{0\}.
$$
$C=S$ は全添字が同じ対角型。例えば底辺 1、等辺各 $3/2$ の三角形の底に子を置き、
頂点に親だけを置けば $\theta=1/2$ で、単一の行列階数では出ない重みになる。
親ごとのブロックは $S$ の全点で分離する。内部の子の直和は $C$ だけで分離し、
他の点には固定ベクトルが残る。従って
$$
 Z=\sum_x m_x^\theta,\qquad H(T)=W\log Z .
$$
$P$ での整数値付値を $d_{xj}=v_P(b_{xj})$ とし、$e\ge1$ で
$r_x(e)=\#\{j:d_{xj}<e\}$ とする。このとき
$$
 \boxed{\ \min_{V\equiv T\bmod P^e}H(V)=W\log\sum_x r_x(e)^\theta.\ }       \tag{2}
$$
$V$ は同じ配列形式の任意の整テンソル。空のとき $\log 0=-\infty$。

**下界。** 各子点で残るラベルに射影し、一つの子点で行 $(x,j)$ を $b_{xj}^{-1}$ 倍する。
結果のテンソルの各行は $P$ で整、合同誤差の付値は $e-d_{xj}\ge1$。
これは非対角項にも成り立つ。他の素点の分母は $P$ に属さない共通元で払える
（局所環 $O_{K,P}$ の有限個の元）。このスカラーは還元後も可逆である。
(1) を適用すると、残った各ラベルの係数が 1 のテンソルの価格を得る。
親・子二回の直和則で右辺となる。上界は消えたラベルを削除すれば達成する。□

**有理素数の合同。** $p$ が不分岐で $P\mid p$ ごとに生き残る親別個数の多重集合が同じなら、
(2) は法 $p^eO_K$ でも等号。共通の形の係数 1 のテンソルから出発し、各 $P$ で親の並べ替え、
子の配置と係数の乗算を各点の行列で行う。これらの行列要素を $P^e$ ごとに CRT で同時に持ち上げる。
写像の出力は法 $p^eO_K$ で目的の配列に等しく、価格は増えない。下界は各 $P$ で適用できる。
したがって単に $pO_K$ では一つの係数が全素点で同時に消えない、という議論では不十分である。
固定された対角形の代替しか許さない場合、上界の構成は使えなくても下界は残る。

**複数の値と積。** 一つの子点だけ $e_{x,j}$ を $e_{x,j}\otimes v_{xj}$ に替え、
係数をこの非零整ベクトルに吸収してもよい。$d_{xj}$ は成分付値の最小。
各行で最小付値成分を選んで同じ証明が通り、逆向きにはその点の線形写像でベクトルを作れる。
また同じ $S,C$ 上のテンソル積は親と子の直積、スカラーの深さは和。任意の冪にも (2) を適用できる。
異なる集合の重なりを持つ一般のネットワークにはこの形を仮定できない。

## 3. 総量の上限

一つの $P$ における (2) の最小価格と $H(T)$ の差を、下がった分が正となるよう $g_P(e)$ と書く。
$\mu_{xj}=m_x^{\theta-1}/Z$ は確率分布。$0\le t\le1$ で $t^\theta\ge t$ より
$$
  1-\exp(-g_P(e)/W)
   =1-\frac{\sum_x r_x(e)^\theta}{Z}
   \le\sum_{d_{xj}\ge e}\mu_{xj}.                                  \tag{3}
$$
$d=[K:\mathbb Q]$、$\mathcal NP$ を絶対ノルムとする。**すべての精度を同時に足しても**
$$
 \sum_P\frac{\log\mathcal NP}{d}\sum_{e\ge1}(1-\exp(-g_P(e)/W))
 \le \sum_{xj}\mu_{xj}\frac{\log|N_{K/\mathbb Q}b_{xj}|}{d}
 \le h,                                                           \tag{4}
$$
ただし全複素像で各成分の絶対値は $\le\exp h$。
一つの深さ $a$ が右辺でちょうど $a$ 回数えられることと主イデアルのノルム公式で従う。
ベクトルなら各行で任意に固定した非零成分のノルムを上界に使える。
$C=S$ のスカラー型では第一不等式は等号。これは行列単体への相加相乗平均の適用に比べ、
**任意の合同持ち上げの最低価格**と、親別配置を持つ非対角のテンソルまで与える。

異なる有理素数 $p$ ごとに法 $p^{a_p}$ で $c>0$ 以上節約できたとする。
$P\mid p$ の分岐指数を $e_P$ とすれば $1\le e\le a_p e_P$ の全精度で $g_P(e)\ge c$。
$\sum_{P\mid p}e_P\log\mathcal NP=d\log p$ より
$$
 \sum_p a_p\log p\le\frac{h}{1-\exp(-c/W)}\le h(1+W/c).              \tag{5}
$$
特に外部 `transfer` の $A$ をここでは $A_0$ と書くと $h=4A_0$ が取れる。
$|\mathcal P|$ は $\le4A_0(1+W/c)/\log2$ であり、必要な
$10A_0(1+300(W+1)/c)$ より厳密に小さい。
余分な点を置くと必要数は減らない。零代替の場合も、`real` の零への値は 0 なので
`real` での節約があれば `val` での上の必要条件に入る。
これは `transfer` 自体を使わずに得た上限で、単にその結論を対偶にしたものではない。
素数を $\log p$ で重み付けしたり、同一素数の深さを全部使っても (5) が限界になる。
任意のアデールの誤差配分や、別の形の `Cost.Data` の存在を否定する主張ではない。

## 4. 山村の二層への適用

[実際の多項式と残余量](fully-split-square-model.md#結論)の記号で、$K=\mathbb Q(\zeta_n)$、
親 $x=y^q$、子 $y$ は全原始 $n$ 乗根、$b_y=A(y)$ とする。
$P\mid p\equiv1\bmod n$ の変更は親子の置換なので (2) の CRT 条件を満たす。
$\theta=1$、$N=\varphi(n)$ とすれば
$$
 N\big(1-e^{-g_P(e)/W}\big)=\#\{y:v_P(A(y))\ge e\}.
$$
従って深さ $2a$ の一点と深さ $a$ の二点は異なる価格曲線を持つが、左辺を足すとともに $2a$。
$\theta<1$ なら同じ親に二点の場合の $Z$ の損失は $q^\theta-(q-2)^\theta$、
異なる親では $2(q^\theta-(q-1)^\theta)$。前者が大きい。どちらも (3) に従う。
特に [平方模型](fully-split-square-model.md) では一精度の節約は高々
$W\log(N/(N-2))$、たとえ素数や深さが巨大でも変わらない。

共役除去も実際に読める。$\theta=1$ のままスカラー $A(y)$ と
ベクトル $(A(y),A(y^{-1}))$ で上式の右辺を取り、その差を全精度で足すと
$\sum_y(v_P(A(y))-v_P(A(y^{-1})))_+=v_p(E_n)$。
下層でも同様に計算し、差の正部分で $v_p(U)$ を得る。
[旧 #408 の Smith 圧縮](https://github.com/porarrirr/yamamura-conjecture/blob/c34f0294ea0e9d729e4f6d4506cd3dc21123d710/research/strategies/alternating-smith-odd-layer-compression.md)
は層の幅の奇偶を読む。ここで得たのは配置を変えた場合を含む最適価格とその総量の上限である。

**微分を加える場合。** $p>n$ で $A'(y)=0$, $A''(y)=Ln y^{-1}/(y-1)$ は後者が単元。
同じ添字の印を $(A(y),A'(y))$ にしても (2) は変わらない。
$(A(y),A'(y),A''(y))$ にすると全行で深さが零、正の節約は不可能になる。
逆に積 $A(y)A''(y)$ では深さは元通り。
一般に各行の成分が $A(y)^i(A''(y))^j$ の有限個の単項式なら最小の $i$ 倍の深さとなる。
これで次数 $n$ の非停留模型を区別できる印と、上層の消滅情報を保持する印の違いが分かる。
微分の**異なる根どうしの線形関係**を利用する余地は残る。

## 5. 残る命題

[#897 §5](https://github.com/porarrirr/yamamura-conjecture/blob/7976cf259c6cfd41d958361c323be35058cc4b31/research/strategies/fully-split-surplus.md)
は $B=2^{\omega(q-1)-1}$ で $\liminf B\log U/n^2\ge1/6$、
$q-1$ に 5 以上の素因数がある部分族で $1/4$ を与える。
(4) は質量と両立する。最小の不足は、実際の残余素数根ごとに、少なくとも一つの
完全分解 $p$ で上の正部分が奇数だと示すこと（この経路での十分条件）。
同値な形は $U>1$ かつ
$$
 2\sum_p\lfloor v_p(U)/2\rfloor\log p < \log U .
$$
下層が優勢な素数や非完全分解素数の証人も #870 には使えるので、この経路は必要条件ではない。
[#899](https://github.com/porarrirr/yamamura-conjecture/pull/899) の一次マスクは
$p>q$ の既知の奇付値を分離できる。上の存在問題が先に残る。
次に検査すべき仮説は、次数制限つき $A'=LG$ を利用して別の親や別の素数での
代替を相互に制約できるかである。根別に独立な座標を付けるだけでは (4) を越せない。

## 検算

`python3 Yamamura/Research/check_adelic_pairing.py`（Python 3.14.5、標準ライブラリ）で以下を確認。

* $q=3,5,7$ の二種類ずつ計 6 模型で、$b$ の上層ノルム $M$ はそれぞれ 106, 855, 3162 ビットの
  非平方。両層で $\widetilde A$ のノルムが対応する $b$ のノルムの二乗であること、
  第一帯域合同、$M$ と下層ノルム・$20!$・上層微分ノルムとの互いに素性を確認した。
  さらに $b$ の上層乗算行列の先頭行・列を除いた小行列式と $M$ の gcd が 1。
  よって $p\mid M$ で階数低下はちょうど 1。$p\ne q$ で分離的なので、全素因数で
  一根だけの消滅を因数分解なしで確認できる。これらは基本の $D$ による例である。
* $q=3,5,7$、二つの $u$、$k=1,2,3$ の 18 件で、$q$ 進補正、第一帯域合同、
  両端係数、剰余、微分を整数演算で確認。
* 同じ三素数の最小の完全分解素数で、指定した一重・二重の局所入力、二種類の積、
  精度 1〜5 の計 1,360 成分で、生き残る親別個数と CRT に使う各成分の写像を確認。
* $q=3$, $p=5,7,17,19$ の全 12,240 組 $(t,s,r)$ で $X^3+t+sX+rX^2$ と $\Phi_9$ の gcd を使い
  局所確率上限を確認。$q=5,7,29,41$ で実際の二進相対階数は順に 8, 18, 392, 800。

これは計算部の検算である。冷価格の存在、任意の代替に対する最小性、漸近ふるいを
列挙で証明するものではない。証明グラフ・Lean・固定目標は変更していない。
