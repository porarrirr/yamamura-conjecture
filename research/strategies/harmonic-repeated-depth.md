# 調和多項式の同一素点での反復を、別の終結式で上から抑える

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) の `odd-prime-witness` 用の紙上の補題。
[#897 §5](https://github.com/porarrirr/yamamura-conjecture/blob/7976cf259c6cfd41d958361c323be35058cc4b31/research/strategies/fully-split-surplus.md)
で残った完全分解素数のうち、**補助多項式の値に現れる精度まで**、大きさに上限を置かず反復を制限する。
全点に十分な精度を供給する方法は未解決。後半では、小さい係数から供給できるという期待に対し、候補となる整数の個数に上限を与える。

## 1. 二つの終結式の最大公約数が一致する

$q$ を奇素数、$n=q^2$、$\Phi=\Phi_n$、$N=n-q$、$G=(X^n-1)/(X-1)$、
$L=\operatorname{lcm}(1,\ldots,n)$ とする。
$$
 A=L\left(1+\sum_{i=1}^n X^i/i\right),\qquad
 S=\|A\|_2=L\sqrt{1+\sum_{i=1}^n i^{-2}},\qquad s=\log S .
$$
ノルム $\|\cdot\|_2$ は係数のユークリッドノルム。$[m]_{>n}$ は非零整数の絶対値のうち素数 $p>n$ の部分。
任意の $0\ne W\in\mathbb Z[X]$、$\deg W=k<n$ について
$$
\boxed{
 \left[\gcd_{0\le j\le n}\operatorname{Res}(A,W+j\Phi)\right]_{>n}
 =
 \left[\gcd_{0\le j\le n}\operatorname{Res}(\Phi,A+jW^2)\right]_{>n}
 =:D(W).}                                                   \tag{1}
$$
零の項は gcd で無視する。両側とも $j=0$ では零にならない。
実際、定数項 1 の $F_n=A/L$ は
[OddSquare.irreducible](../../Yamamura/Research/OddSquareGalois.lean) の範囲で既約、$\deg\Phi,\deg W<n$。
右辺の $W^2$ を $W$ で置き換えた整数を $C(W)$ と書く。

$p>n$、$\overline{\mathbf F}_p$ の各原始 $n$ 乗根を不分岐拡大に一意に持ち上げたものを $y$ とし、
$v(p)=1$、$d_y=v(A(y))$、$b_y=v(W(y))$、$v(0)=+\infty$ とおく。
共役な幾何点も一つずつ数える。すると
$$
 v_p(D(W))=\sum_y\min(d_y,2b_y),\qquad
 v_p(C(W))=\sum_y\min(d_y,b_y).                              \tag{2}
$$
従って $C(W)\mid D(W)$ であり、商の付値は $\sum_y\min((d_y-b_y)_+,b_y)$
（$b_y=\infty$ なら寄与零）。例えば $b_y=1$ の点では、初回を除き二回目があるときだけ 1 を数える。
$p\equiv1\bmod n$ では各 $y$ がちょうど一つの上層素点に対応する。

**証明。** 有限個の一次式 $u_i+jv_i$ の付値の和を最小化する。
両係数の付値が同じとき、共通の付値を除いた還元が消える $j$ は法 $p$ で高々一つ。
付値が異なり $v(v_i)<v(u_i)$ のときも $j=0\bmod p$ だけ避ければよい。
対 $(u_i,v_i)$ は同時に零でないとする。式が高々 $n$ 個なら $0,\ldots,n$ のどれか一つで
全ての最小値が同時に達成される。これを $\Phi$ の根での積に適用すれば右辺と $C(W)$ が出る。

左辺は $A$ の根 $\theta$ での積を使う。$p>n$ なので最高次係数 $L/n$ は単元であり、
全ての $\theta$ は整。$\Phi(\theta)$ が単元の根は最小値零。
それ以外は原始根 $y$ の剰余類にある。このとき $d_y>0$ で、
$$
 A'(y)=LG(y)=0,\qquad A''(y)=Ln y^{-1}/(y-1)\in\mathcal O^\times .
$$
従って還元の重複度は 2。根の積表示を還元すれば、この類にちょうど二根がある。
各根で $A(y+T)=A(y)+T^2(\text{単元}+O(T))$ に $T=\theta-y$ を代入すると
$$
 v(\theta-y)=d_y/2=v(\Phi(\theta)).
$$
また $W(\theta)-W(y)$ は $\theta-y$ の倍数。よって
$\min(v(W(\theta)),v(\Phi(\theta)))=\min(b_y,d_y/2)$。
先の一次式の議論を今度は全 $n$ 根に適用し、二根分を足せば (1) と (2) が従う。
奇数深さで $\theta$ が分岐していても同じである。□

[旧 #697](https://github.com/porarrirr/yamamura-conjecture/blob/264376b5d15d46e7b0984b1d88822163673d2b29/research/strategies/ramified-collision-pencil.md)
は定数を動かしたときの衝突を検出し、
[旧 #832](https://github.com/porarrirr/yamamura-conjecture/blob/77f339c409a848099dba5e86ff4b961ae3cf291c/research/strategies/lower-real-orbit-trace-pencil.md)
はノルム多項式の内容から深さを読む。(1) の要点は、$\Phi$ 側で二乗を使う計算を
**$A$ 側の一次の $W$** に移すことにある。$W$ の根の単純性は要らない。

## 2. 全素数共通の上界と、巨大な一素点での帰結

(1) の左辺の $j=0$ と Sylvester 行列の Hadamard 不等式から
$$
 \sum_{p>n}\log p\sum_y \min(d_y,2b_y)
 \ \le\ \log[\operatorname{Res}(A,W)]_{>n}
 \ \le\ K(W):=k s+n\log\|W\|_2 .                            \tag{3}
$$
$A$ の行は $k$ 本、$W$ の行は $n$ 本。ゆえに
$\sum_{p>n,y}\min(\lfloor d_y/2\rfloor,b_y)\log p\le K(W)/2$。
一つの $W$ で異なる $p$ と精度を同時に扱う。$W_i$ を複数使うときも
$b_y=\sum_i v(W_i(y))$、右辺を $\sum_iK(W_i)$ としてよい。
これは $\min(d,\sum t_i)\le\sum\min(d,t_i)$ による。積の次数には制限がない。

例えば $p\equiv1\bmod n$、$\gcd(a,b)=1$、$p\nmid b$ で $a/b\equiv y\bmod p^h$ とする。
この一点で $d_y\ge2h$ なら
$$
 p^{2h}\mid Lb^n+\sum_{j=1}^n (L/j)a^jb^{n-j}\ne0,\qquad
 \sqrt{a^2+b^2}\ \ge\ p^{2h/n}S^{-1/n}.                    \tag{4}
$$
異なる $p$ で同じ $a/b$ が条件を満たせば、右辺の $p^h$ はその積にできる。
より一般に $W(y)\equiv0\bmod p^h$ なら $d_y\ge 2h$ に
$\|W\|_2\ge p^{2h/n}\exp(-ks/n)$ が必要。特に $h=1$ でこれを破る表現がある消滅点は深さ **1**。
$h>1$ で言えるのは深さ $<2h$ までである。

一次の場合、位数だけから得る比較対象は $p^h\mid\Phi_n(a,b)$（斉次化）による
$\sqrt{a^2+b^2}\ge(p^h/q)^{1/N}$。任意の固定 $\epsilon>0$ で $h\log p\ge(1+\epsilon)n$ なら
(4) の高さの下界がこれを漸近的に上回る
（差の対数は $(2/n-1/N)h\log p-1+o(1)$ 以上）。
例えば固定整数 $a\ge3$ で $\operatorname{ord}_p(a)=n$、
$\log p>\tfrac12(1+\log a+\epsilon)n$ なら、十分大きい $q$ でこの根の反復は不可能。
ここでは (4) の整数自体を $L(1+\sum_{j=1}^n1/j)a^n$ で抑えた。該当する $p$ や消滅の存在は仮定しない。

[平方模型](../failures/fully-split-square-model.md) の次数 $n$ の代表では
消滅類に一根しかなく、二倍の移送ができない。逆に高次数で微分を保つ代表は、
最高次係数が単元であっても (3) の $n\log\|W\|_2$ がその次数倍になる。
定数項は (4) の $Lb^n$、(3) の $S$、$j=0$ の非消滅に入る。
小さい定数移動なら類似の不等式も成り立ち得るため、これだけで定数 1 を特徴付けたとは言えない。

## 3. $U$ への接続と、異なる素点を対にする費用

この節の和は $p\equiv1\bmod n$ だけを使う。#897 の上層残存深さは
$a_y=(d_y-d_{y^{-1}})_+$。**共役を除いた後にも等式がある。**
$A^\vee=X^n A(1/X)$ とし、$J(W)=[\gcd_{0\le j\le n}\operatorname{Res}(\Phi,A+j A^\vee W^2)]_{>n}$ とおくと
$$
 v_p(J(W)/J(1))=\sum_y\min(a_y,2b_y),\qquad
 J(W)^2=\left[\gcd_{0\le j\le n}\operatorname{Res}(A,A^\vee W^2+j\Phi^2)\right]_{>n}.
$$
第一式は $\min(d_y,d_{y^{-1}}+2b_y)$ から $\min(d_y,d_{y^{-1}})$ を引いたもの。
第二式では $A$ の二根 $\theta$ で $v(\Phi(\theta)^2)=d_y$。
$1/\theta$ は $1/y$ から付値 $d_y/2$ だけ離れ、そこでの微分も零だから
$A^\vee(\theta)\equiv\theta^n A(1/y)$ が付値 $d_y$ 以上の精度で成り立つ。
同様に $W(\theta)^2$ の付値を $d_y$ で切ると $\min(2b_y,d_y)$。
従って §1 の一次式の議論で二根の各々が同じ最小値を与える。
これは $p>n$ 全体で成立する。特に $J(W)/J(1)\mid D(W)$ で、(3) の上界をそのまま使える。

$E_q$ は下層でも同様に共役との gcd を除いたノルムである。
$\sum_y a_y$ から $\min(v_p(E_q),\sum_y a_y)$ 個の単位を任意に削り、
残りを $r_y$ とすれば $0\le r_y\le d_y$、$\sum_y r_y=v_p(U)$。
$W_i$ の族について $K=\sum_i K(W_i)$、$b_y=\sum_i v(W_i(y))$ とおく。
$$
 T=\sum_{p,y}(\lfloor r_y/2\rfloor-b_y)_+\log p,\qquad
 m_p=\#\{y:r_y\text{ が奇数}\}.
$$
$\infty$ を引いた正部分は零とする。各点の二個ずつの取り出しに (3) を使うと
$$
 \log U\le K+2T+
 2\sum_p\lfloor m_p/2\rfloor\log p+
 \sum_{p:\,v_p(U)\ {\rm odd}}\log p .                         \tag{5}
$$
従って $U$ が平方なら、任意の固定 $0<\epsilon<4/3$、$Y=n^{7/3-\epsilon}$ について
$$
 K+2T+2\sum_{p>Y}\lfloor m_p/2\rfloor\log p
 \ \ge\ (c-o(1))\,n^2/B,                                      \tag{6}
$$
$B=2^{\omega(q-1)-1}$、$c=1/6$、$q-1$ が 5 以上の素因数を持つ部分族では $c=1/4$。
ここだけ #897 §4 の $p\le Y$ の異なる素点の対の上界と §5 の下界を使用した。
例えば $K=o(n^2/B)$ の範囲で、(6) は**任意の大きさの素数でも指定された精度内の反復を除去した後**の必要条件になる。
$T$ が小さくても、巨大素数で二点の深さがともに 1 なら右辺を支払える。
対の費用は深さそのものの再加算ではない。

**初回の消滅だけから使える別の十分条件。**
有限集合 $\mathcal P$ の各完全分解素数で、下層に消滅なし、上層にただ一つの消滅 $y_p$ があり、
少なくとも一つの $W_i$ がその点で法 $p$ で消えるとする。
$H=\sum_{p\in\mathcal P}\log p$ とすれば
$$
 \sum_{\substack{p\in\mathcal P\\v_p(U)=1}}\log p\ \ge\ 2H-K. \tag{7}
$$
実際、このとき共役消去も下層との相殺もなく、(3) 左辺への各寄与は深さ 1 なら $\log p$、
それ以外なら少なくとも $2\log p$ である。$2H>K$ なら $U$ は非平方で、
他の素数にどれほど大きい偶数深さがあってもよい。
$\mathcal P$ の条件は $\gcd(A,G)\bmod p$ が一次、その根の位数が $n$、
$(\prod_i W_i)(y_p)=0\bmod p$ で検査できる。
この経路で特に短い未証明命題は、各残余素数根でこのような $\mathcal P,W_i$ を $2H>K$ 付きで得ること。
これは必要条件ではなく、次の制約がある。

## 4. 小さい係数による一様な被覆の限界

$R_n=|\operatorname{Res}(\Phi,A)|$ とする。$q\to\infty$ とし
$0<t\le\tfrac12\log R_n$、$X=e^t$。次の条件を満たす整数 $D>1$ の個数を数える。
ここでは $A$ の消滅条件を**全て外す**。

$D\le X$ であり、任意個の非零 $W_i\in\mathbb Z[X]$、$k_i=\deg W_i<n$ が存在して
$$
  D\mid\prod_i|\operatorname{Res}(\Phi,W_i)|,\qquad
  \sum_i K(W_i)<2\log D .                                    \tag{8}
$$

この個数は一様に
$$
 \boxed{\displaystyle
 \le \exp\left(\frac{t^2}{ns}+O\left(\frac{t}{\log n}\right)\right)
 \ \le\ X^{1/2+o(1)} .}                                      \tag{9}
$$
従って $X\to\infty$ のとき $X^{1/2+\delta}$ 個以上の異なる整数をこの高さ評価だけで一様に覆えるという補助主張は、
任意の固定 $\delta>0$ で成り立たない。$t=o(n^2)$ では上限は $X^{o(1)}$ まで下がる。

**証明。** $A_j=[X^j]A$、$c_r=\sum_{j\equiv r\bmod q}A_j$ とすると、有限 Fourier 直交性から
$$
 \sum_{y\ {\rm primitive}}|A(y)|^2
 =n(S^2+2A_0 A_n)-q\sum_{r=0}^{q-1}c_r^2
 \ \le\ (n-q)(S^2+2A_0 A_n).
$$
ここは複素根。$j=0,n$ が同じ指数に畳まれる項を含めた。実際には $c_r^2$ の交差項でさらに
$2(n-q)A_0A_n$ を引ける。$r=0$ の $A_0 A_q$ だけでも
$q A_0 A_q=L^2\ge(n-q)A_0A_n$ で、正係数だからである。
よって相加相乗平均で $R_n\le S^N$。従って (8) なら
$\sum k_i<2t/s\le N$ であり各終結式は非零。
定数多項式は全て掛けて一つの正整数 $a$ にまとめ、$a=1$ なら捨てる。
$K(a)=n\log a$、$|\operatorname{Res}(\Phi,a)|=a^N$ なので (8) は変わらない。
$2t\le\min(s,n\log2)$ なら該当なし。

多項式の個数 $m$ は $1+2t/s$ 未満。各 $h_i=\lfloor\log\|W_i\|_2\rfloor$ と次数を先に指定する。
$s=n+o(n)$（素数定理）、$t=O(n^2)$ より指定の総数は $\exp(O((t/n)\log n))$ 以下。
各係数の絶対値は $e^{h_i+1}$ 以下なので、全多項式の選択数の対数は、指定を固定して
$$
 \sum_i(k_i+1)(h_i+O(1))
 \le \sum_i\frac{(s k_i+n h_i)^2}{4sn}+O(t/n)
 \le \frac{t^2}{sn}+O(t/n).
$$
各選択で終結式積の対数は Hadamard により
$\sum_i(k_i\log\sqrt q+N\log\|W_i\|_2)=O(t)$。
従って約数の個数は $\exp(O(t/\log n))$ 以下。
実際、$\sqrt t$ 以下の各素数で指数の選び方は $O(t)$ 通り、残りは重複込みで $O(t/\log t)$ 個の素因数である。
これを掛けて (9) を得る。□

例えば反復候補の精度 $h_{p,y}\le b_y$ に対し $D=\prod p^{\sum_y h_{p,y}}$ と置けば、
完全分解により (8) の整除が成立する。$D^2>R_n$ の場合はそもそも全部を反復で賄えない。
$D^2\le R_n$ の場合、(3) の $K$ だけで反復を排除するには (8) の狭い集合に入る必要がある。
定数多項式 $W=p$ では同じ $p$ の上の全点が一斉に入るが、これも (9) に含まれる。
(7) の一点ずつの用途では、定数因子が供給する異なる素数の対数和は高々 $\log|a|$ で、
その素数を $\mathcal P$ から取り除いても $2H>K$ は保てる。
なお (7) で $2H>\log R_n$ なら $R_n$ 自体でも深さ 1 を強制できる。
(9) は実際の $A$ の因数がこの集合を避けるという確率論的主張ではなく、
(3) の中央の終結式を直接計算する手法も制限しない。

## 5. 独立検算

[専用コード](../../Yamamura/Research/check_harmonic_repeated_depth.py) をリポジトリ直下で
`python3 Yamamura/Research/check_harmonic_repeated_depth.py` として実行。Python 3.14.5、標準ライブラリのみ、最終実行は実時間 52 秒、ユーザー CPU 時間 24 秒。
素数は $p-1$ の完全分解と原始元を用いて確認。根の直接評価は精度 $p^{10}$、
終結式は整数 Sylvester 行列の分数なし消去を使った。指定素数の (2) と、全 $p>n$ 部分の (1) を別々に比較した。

* 実際の $(q,p)=(3,1531),(3,113564970051005791),(5,4572551),(5,19970551)$ で
  消滅する根の一つを選び、その根で $b_y=1$ の一次式を使用。$(v_p(D(W)),v_p(D(W)/C(W)))$ は全て $(1,0)$。
* 深さを試す対照用に $(3,19),(5,101)$ の各組で定数項を $L(1+t)$ に変えた。
  $d=1,2,3,4,4,5,6,7$ とし、二次式の $W$ も含めて各組で順に
  $(1,0),(2,1),(3,1),(2,1),(4,2),(4,2),(6,3),(7,3)$。
  これらは移送の検算であり、実際の定数項での反復例ではない。
* 共役消去の対照用に $(3,130594231)$ で定数項を同様に変え、逆元の二点の深さを $4,1$ とした。
  精度 $p^6$ の直接評価と比較し、$b_y=0,1,2$ で $v_p(J(W)/J(1))=0,2,3$。
  各回で $J(W)^2$ の等式も $p>9$ の全体で確認した。
* $(q,a)=(5,22),(7,5)$ では $p=\Phi_n(a)$ がそれぞれ
  $705429635566498619547944801$, $227376585863531112677002031251$ という素数で、
  $W=X-a$ は $S^2(1+a^2)^n<p^4$ を満たす。位数条件を実現しても反復が許されない例。
  実際は両方とも $A(a)\not\equiv0\bmod p$ で、(7) の証人ではない。

(1)〜(9) は紙上の議論。Lean 形式化、証明グラフの変更、残余集合での $U$ の非平方性の証明は行っていない。
