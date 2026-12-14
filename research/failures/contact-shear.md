# 三添字テンソルでは臨界値の原点が消える

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) の補助主張を検査した。
奇素数 $q$, $n=q^2$, $L=\operatorname{lcm}(1,\ldots,n)$ とし、
$A_t(X)=L(t+\sum_{k=1}^n X^k/k)$ とする。ここで目標は $t=1$。
親 $x$ は原始 $q$ 乗根、子 $y$ は原始 $q^2$ 乗根で、$x=y^q$ とする。

**退ける主張。** 次のテンソルの制限に単調な測定量だけから、各素数で二層の積の付値の偶奇や、
二層とも深さ 1 のときの積の単元符号が決まる。
$$
 T(a,b)=\sum_y e_{y^q}\otimes e_y\otimes(1,a_{y^q},b_y),
 \qquad a_x=A_t(x),\ b_y=A_t(y).
$$

## 可逆な変換

第三因子で $(w,u,v)\mapsto(w,u+cw,v+dw)$ とすれば、親と子の値に独立に $c,d$ を足せる。
逆写像は $-c,-d$ を使う。従って制限で増えない量は等しい。
[OpenAI の Layout.Res](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L167-L182)
を [ContactLayout.lean](../../Yamamura/Research/ContactLayout.lean) に抜粋移植し、
[ContactShear.invariant](../../Yamamura/Research/ContactShear.lean) で任意の可換環と有限親子集合について証明した。
特に $c=d=L(t'-t)$ とすれば二つの定数項を結ぶ。
整数移動なら有限素点で両方向とも作用素ノルムは 1 以下なので
[アデール比較定理](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L384-L416)
の有限素点の各測定量でも同じ結論になる。無限素点の局所測定ではこのノルム条件を主張しない。
比較定理そのものは移植していない。

## 値の座標を固定しても残る自由度

[臨界値の差の計算](../strategies/prime-power-contact-spread.md) から次の強い制限が従う。
$p\ne q$ の上の各局所整数環では、親ごとに差が単元になる二つの子がある。
各親の子の行 $(1,a_x,b_y)$ から先頭行を残りの行すべてで引き、
単元の差を 1 に正規化し、これで第三列を掃き出す。子の添字だけの可逆な整変換で、
その親の行は
$$
 (1,a_x,0),\qquad (0,0,1),\qquad 0,\ldots,0
$$
になる。全親について直和を取れば一つの子の線形変換である。
従って **第三因子を固定しても**、この変換と逆変換で不変な量には上層の零点情報が残らない。
$q$ の上では元々 $A_1$ は全て単元。この議論の非分岐部分は紙上の証明である。

## 同じ非定数係数での反例

[過去の例](https://github.com/porarrirr/yamamura-conjecture/blob/712d58eb38e04a73b6925ab587072bb9746db097/research/failures/shift-uniform-prime-square-collision-barrier.md)
の $q=5,p=601$ で定数項を変える。各欄は $A_t$ を使った終結式の
（付値、最初の非零桁）である。

| $t$ | 導手 5 | 導手 25 | 単元積の二次指標 |
|---:|---:|---:|---:|
| 1 | (0,475) | (0,474) | +1 |
| 334 | (1,90) | (1,200) | +1 |
| 1536 | (1,200) | (1,291) | −1 |
| 32187 | (2,207) | (1,508) | −1 |

Python 3.14.5 で `python3 Yamamura/Research/check_contact_spread.py`。
$301^{601^2}$ は法 $601^3$ で位数 25 であり、非自明な 24 個のべきで全ての値を直接掛けた。
下三行は山村予想の反例ではない。定数項 334 と 1536 の例は同じ付値分布でも局所平方性が異なる。

## 原点を固定した合同検査

[MarkedContact.prime_symmetric_of_marks](../../Yamamura/Research/MarkedContact.lean) は実際の $t=1$ の
二つの整数終結式を $R,S$ として次を証明する。$de$ が非零平方で
$$
 R\equiv du\pmod{dm},\quad S\equiv ev\pmod{em},\quad uv\text{ が法 }m\text{ で非平方}
$$
ならガロア群は $S_{q^2}$。実際 $R/d$ と $S/e$ は整数で、積が平方なら
法 $m$ での像も平方になる。$m=p$, $d=p^i$, $e=p^j$ のとき $i,j$ は異なる奇数でもよく、
必要な精度は各層で $p^{i+1},p^{j+1}$。分解型や消滅点数の仮定はない。
任意の奇平方でも全導手積の二分解に対して `symmetric_of_marks` が使える。
この判定は二つの値を直接使う。テンソル測定量からこれらの合同を得たわけではない。

未解決なのは残余根ごとに実際の定数項で証明書を得ること。
上層の零点を追うには少なくとも子の任意の線形混合を禁じる追加構造が要る。
