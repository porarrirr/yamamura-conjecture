# 調和トレース格子の全分母と、突出だけを取り出す二列の小行列式

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) の `odd-prime-witness` に関する紙上の結果。
[突出の前稿 §1](../failures/harmonic-dominant-depth.md) の格子を決定する。
元の逐次極小の下界は**対象素数での上層全点の反復の上界**と同値で、
突出以外の反復も含む。一方、下層を伴う部分だけなら、格子の商の上位二つの不変因子の比で
[孤立点の稿 (2a)](harmonic-isolated-contact.md) の $J'$ を主項の精度で測れる。
さらに素因数分解や根体の整数環の計算なしで、非孤立の突出の積と、その首位の根を全深さで復元できる。
$J'$ の漸近上界、残余素数根の奇付値は未解決。

## 1. どの分母まで許されるか

$q$ は奇素数、$n=q^2$、$d=n-q$、$L=\operatorname{lcm}(1,\ldots,n)$ とし、
$$
 A=L\left(1+\sum_{i=1}^n X^i/i\right),\quad
 A'=L\Phi_q\Phi_n,\quad E=\mathbb Q(\theta),\quad A(\theta)=0,
 \quad K=\mathbb Q(\zeta_n),\quad a=A(\zeta_n).
$$
[OddSquare.irreducible](../../Yamamura/Research/OddSquareGalois.lean) より $[E:\mathbb Q]=n$。
$y$ は位数 $n$ の根を走り、$u_y$ は $u\in K$ の $\zeta_n\mapsto y$ による像。
$$
 e_y(T)=\frac{A(y)-A(T)}{y-T},\qquad
 \mathcal T(u)=\sum_y u_y e_y(\theta),\qquad
 \Lambda_S=\mathcal O_E\cap\mathcal T(\mathcal O_K[1/S]).
$$
$S$ は任意の素数 $p>n$ の集合とする。完全分解の仮定はこの節と次節には不要。
$v_{\mathfrak p}(p)=1$ として
$$
 I_S=\prod_{p\in S}\prod_{\mathfrak p\mid p}
 \mathfrak p^{\lfloor v_{\mathfrak p}(a)/2\rfloor},
 \qquad m_S=\mathcal N I_S .
$$
積は有限個の非自明な因子しか持たない。次が成立する。
$$
 \boxed{\Lambda_S=\mathcal T(I_S^{-1}),\qquad
 [\Lambda_S:\mathcal T(\mathcal O_K)]=m_S.}                 \tag{1}
$$

**証明。** $A=\sum_i c_iX^i$ とする。$e_y(\theta)$ の $y^j$ の係数は
$\sum_{i>j}c_i\theta^{i-1-j}=-\sum_{i\le j}c_i\theta^{i-1-j}$。
各有限素点で $\theta$ が整なら左辺、そうでなければ右辺が整である。
従って $e_y(\theta)$ は合成体で整、$\mathcal T(\mathcal O_K)\subset\mathcal O_E$。
ここで $\mathcal T(u)$ は $K$ のトレースを係数ごとに取ったものなので $E$ に入る。

$\theta$ の全共役 $t$ を走らせると
$$
 \sum_t e_y(t)e_z(t)=-\mathbf1_{y=z} A(y)A''(y),\qquad
 A''(y)=\frac{Ln}{y(y-1)}.                                   \tag{2}
$$
$\sum_t(y-t)^{-1}=A'(y)/A(y)$ の差と微分による。$A(y)\ne0$ なので単射性も従う。
この計算は各 $t$ において $\mathcal T(u)$ の有理係数表示を評価するもので、
$K$ と $E$ の線形無関連性は要らない。

$p\in S$ で $n$ 乗根を不分岐拡大に取り、$v(p)=1$、$a_y=v(A(y))$ とする。
$\mathcal T(u)$ が局所整なら (2) により
$$
 -u_y A(y)A''(y)=\sum_t e_y(t)\,\mathcal T(u)(t)
$$
は整。$A''(y)$ は単元なので、まず $v(u_y)\ge-a_y$。
$a_y>0$ なら還元した $A$ の $y$ での重複度はちょうど 2 である。
最高次係数 $L/n$ が単元であり、$y$ と同じ剰余類の根 $t$ は二つある。
各々 $A(t)=A(y)+(t-y)^2(\text{単元})$ より $v(t-y)=a_y/2$。
この $t$ では $z\ne y$ の全項が $v(u_z e_z(t))=v(u_z)+a_z\ge0$ である。
従って $y$ の項も整で、$v(u_y)\ge-a_y/2$。$u_y$ は不分岐拡大に入るので
$v(u_y)\ge-\lfloor a_y/2\rfloor$。逆にこの条件なら同じ二根で整、他の根では
$v(e_y(t))=a_y$ なので各項が整である。
Frobenius 軌道ごとに一つの素イデアルに戻せば (1) となる。
指数は分数イデアルの指数公式による。□

$S$ 外では**入力**を整に制限している。
$\mathcal O_E\cap\mathcal T(K)$ への無条件の置換はできない。
実際 $\mathcal O_K$ のトレース双対全体も上記の係数表示から $\mathcal O_E$ に写る。
例えば $1/q$ はべき基底上のトレース
$n\mathbf1_{n\mid j}-q\mathbf1_{q\mid j}$ によりこの双対に入るが、
$\mathcal O_K[1/S]$ には入らない。$q$ では $a$ は単元なので同じ床関数を足してもこの差は埋まらない。

## 2. 最短の一元から最後の逐次極小まで

全埋め込みの絶対値の最大を $\|\cdot\|_\infty$ とし、$\mu_i$ はこのノルムでの
$\Lambda_S$ の第 $i$ 逐次極小、$\mu_S=\mu_d$ とする。
$C=n(4n)^4$ として
$$
 \boxed{\frac{L}{24C}m_S^{-1/d}\le\mu_1\le\mu_S\le
 2d^2 C L m_S^{-1/d}.}                                       \tag{3}
$$
従って一様に $\log\mu_i=\log L-(\log m_S)/d+O(\log n)$。

**証明。** 前稿の係数評価を確認しておく。$r=|t|\ge1$ なら
$$
 (1-X)A(X)/L=1-\sum_{j=2}^n X^j/(j(j-1))-X^{n+1}/n
$$
で $j>\lfloor3n/4\rfloor$ の和の係数絶対値和は $1/\lfloor3n/4\rfloor-1/n\le1/(2n)$。
従って $r^n/(2n)\le2r^{3n/4}$、$r^n\le(4n)^4$。差商展開で $|e_y(t)|\le C L$。

同じ多項式の $y$ での実部は
$\sum_{j=2}^n (1-\Re y^j)/(j(j-1))+(1-\Re y)/n$。
$j=2,3$ だけでも $|1-y|^2/24$ 以上である。
実際 $|1-y|\le|1-y^2|+|1-y^3|$ を使えばよい。
従って $|A(y)A''(y)|\ge L^2 n/24$ で、(2) から
$\|u\|_\infty\le24C\|\mathcal T(u)\|_\infty/L$。
なお $|A(y)|$ 自体にも定数倍の下界がある。[積分表示](harmonic-isolated-contact.md) で
$\Re(y/(1-sy))\ge-1/(1+s)$ なので $\Re(A(y)/L)\ge1-\log2$。

非零の $u\in I_S^{-1}$ なら $(u)I_S$ は整イデアル、従って
$\|u\|_\infty\ge m_S^{-1/d}$。逆に $m_S>1$ で $I_S^{-1}/\mathcal O_K$ の代表を
べき基底の単位立方体に取り、各辺を $m_S^{1/d}$ 未満の最大整数に等分する。
同じ小箱の異なる代表の差 $u$ で $\|u\|_\infty\le2d m_S^{-1/d}$。
$m_S=1$ なら $u=1$。$u\zeta_n^j$（$0\le j<d$）は独立かつ同じ上界を満たし、
各像のノルムは $dCL\|u\|_\infty$ 以下。これで (3) が従う。□

## 3. (2a) との正確な関係

ここから $S$ は完全分解素数 $p\equiv1\pmod n$ の任意の集合。
上層の深さを $a_1\ge\cdots\ge a_d$、下層（位数 $q$）の最大を $b$、
$h=\max(a_2,b)$、$g=(a_1-h)_+$ とする。$R_e=|\operatorname{Res}(\Phi_e,A)|$、
$B=2^{\omega(q-1)-1}$、$Q=n^2/B$ とおく。
$J(S)=\sum_{p\in S,h>0}g\log p$ とし、$J'(S)$ はこの和の $g$ を
$(g-\lfloor Z/p\rfloor-\lambda b)_+$ に置き換えたもの。
(2a) の $Z=n^{3-\epsilon},\ \lambda=n^{1/2-\epsilon},\ 0<\epsilon<1/2$ なら
$$
 0\le J(S)-J'(S)\le
 O((Z/n)\log Z(1+\log(Z/n)))+\lambda\log R_q=o(Q).
$$
$1+jn$ 全体に和を広げ、$\log R_q=O(n^{3/2}),\ B=n^{o(1)}$ を使った。
同稿の対数付きの選択でもよい。

$k_i=\lfloor a_i/2\rfloor$、
$V(S)=\sum_{p\in S}\sum_{i\ge2}a_i\log p$、
$F(S)=\sum_{p\in S,h=0}2k_1\log p$ とおく。(1) より
$$
 2\log m_S-J(S)=F(S)+
 \sum_{p\in S,h>0}\left(\min(a_1,h)-(a_1\bmod2)+2\sum_{i\ge2} k_i\right)\log p.
                                                               \tag{4}
$$
括弧は非負かつ $2\sum_{i\ge2}a_i+b$ 以下。よって
$$
 J'(S)+F(S)\le 2\log m_S\le J'(S)+F(S)+2V(S)+o(Q).
$$
(3) により $2d\log(L/\mu_S)=2\log m_S+O(d\log n)$。
従って $\log\mu_S\ge\log L-o(n/B)$ は $2\log m_S=o(Q)$ と同値。
孤立した深い点も、同深さ $(2r,2r)$ の上層二点も $J$ には零で格子には寄与し得る。
逆に $(1,1)$ では格子から $V$ を読めない。これらは局所の重みの比較であり、
実際の定数項でそうした分布が無限に起きるという主張ではない。
$F=0$ かつ $V=o(Q)$ を別途得た場合には元の格子でも $J'=o(Q)$ と同値になる。
(2a) で捨てた分の上界を使えばここで $V$ を $V'$ に替えてもよい。

**下層限定。** $S_L=\{p\equiv1\pmod n:p\mid R_q\}$ の任意の部分集合 $S$ では $F=0$。
特に上層が高々一点ずつなら $2\log m_S=J'(S)+o(Q)$。
複数点を許す場合でも、有限群 $\Lambda_S/\mathcal T(\mathcal O_K)$ の
大きい順の不変因子を $s_1,s_2,\ldots$（1 で補う）とすると
$$
 \boxed{J'(S)=2\log(s_1/s_2)+o(Q)\qquad(S\subseteq S_L).}   \tag{5}
$$
実際 (1) と完全分解により $v_p(s_i)=k_i$。
$|2(k_1-k_2)-(a_1-a_2)|\le1$ かつ $0\le a_1-a_2-g\le b$。
総誤差は切断前で $2\log R_q$ 以下。従って
$2\log m_S-J'(S)=2\log(s_2^2s_3\cdots s_d)+o(Q)$ と余分な条件も明示できる。
一般の上層二点では丸め誤差をこれだけ安くは扱えない。例えば $(3,2)$ で $k_1=k_2$、
$(2,1)$ で $2(k_1-k_2)=2$ となり、下層なしならいずれも $g=1$ である。

**体判別式との比較。** $p>n$ では上層、下層すべての幾何点 $y$（$y\ne1$）について
$$
 v_p(|\operatorname{disc}\mathcal O_E|)=\#\{y:v(A(y))\text{ が奇数}\}.
$$
実際、不分岐基礎拡大で全剰余根を分離すれば、単根は指数零、
二重根の類のモニック二次因子は $y$ を原点として定数係数の付値 $a_y>0$、
一次係数の付値 $\ge a_y$ となる。他因子は $y$ で単元で $A'(y)=0$ だからである。
従って二次判別式の付値は $a_y$。平方因子を抜けば奇数時だけ付値 1 の分岐二次拡大となる。
不分岐拡大で整数環は基底変換され判別式付値は変わらない。
従って前稿 (3a) の右辺は $2\log m_S$ に下層の同じ反復量を足したもので、
差は $\log R_q$ 以下。これは同じ $S$ に限った比較である。

## 4. 反復全体を経由せず、非孤立の首位を全精度で抽出する

ここでは $p>n$ の非分解素数も幾何点を一つずつ数える。
$e$ と $e_0$ をそれぞれ $A^{-1}\bmod\Phi_n, A^{-1}\bmod\Phi_q$ の
べき基底での最小正分母とする。
$C=e A^{-1}\bmod\Phi_n$ と $XC\bmod\Phi_n$ の整数係数列を $v,w$ として
$$
 \Delta=\gcd(e,\ v_iw_j-v_jw_i\ (i<j)),\qquad
 H=\left[\gcd\left(\Delta,\frac{e}{\gcd(e,e_0)}\right)\right]_{>n}.
$$
$[x]_{>n}$ は $n$ 以下の素因数を全て除く操作。
$[x]_y$ は $y$ を割る素数だけを全深さで残す操作で、反復 gcd で足りる。
$$
 \boxed{\log[H]_{e/H}=J,\qquad \log[H]_{e_0}=J(S_L),\qquad
             H/[H]_{e/H}=M_0.}                               \tag{6}
$$
$M_0$ は上層一つ、下層零の消滅の全深さを掛けた孤立部分。

**証明。** $p>n$ で評価行列は不分岐拡大上ユニモジュラーだから
$v_p(e)=a_1,\ v_p(e_0)=b$。二列を評価行列で左から変換しても二次小行列式の生成イデアルは不変。
$y,z$ 行の小行列式は $e^2(z-y)/(A(y)A(z))$、最小付値は $a_1-a_2$ である。
従って $v_p(H)=g$。$g>0$ なら一意の首位は Frobenius 固定で完全分解し、
$v_p(e/H)=h$。これで (6) が従う。□

**根の復元。** $H>1$ なら $v$ の成分と $H$ の gcd は 1。
$\sum_i c_iv_i=1\bmod H$ を解き $r=\sum_i c_i w_i\bmod H$ とすれば
$w=rv\bmod H$。各 $p\mid H$ で首位の根 $y$ に評価すると $C(y)$ は単元なので
$r=y\bmod p^g$。さらに $M=[e]_H$ として $H$ から $M$ まで法 $D$ を
$\gcd(D^2,M)$ に上げつつ $\Phi_n$ で Newton 持ち上げを行う。
$\Phi_n'$ は単元であり、得た $r$ は各 $p\mid M$ で $y\bmod p^{a_1}$、
従って $A(r)=\Phi_n(r)=0\bmod M$ を満たす。
これは[孤立点だけの復元式](harmonic-auxiliary-polynomial.md)が直接使えない場合にも通用する。
例えば $N=[e]_{[H]_{e/H}}$ を取れば、非孤立の突出を持つ全素数で
$$
 \log\gcd(N,W(r)^2)
 =\sum_{h>0,\ g>0}\min(a_1,2v_p(W(y)))\log p
 \le\log|\operatorname{Res}(A,W)|
$$
が任意の $0\ne W\in\mathbb Z[X]$, $\deg W<n$ で成立する。
最後は[反復の稿 (2)](harmonic-repeated-depth.md)である。
従って首位以外を数えずに候補 $W$ の供給精度を一括で検査できる。
$N$ は $J$ の積より大きいことがあり、$M_0$ と異なり $U$ に同じ深さが残る保証はない。

[旧 #420](https://github.com/porarrirr/yamamura-conjecture/blob/de99e8d7d31f27b7af26d7aed211b7b5a89b5413/research/strategies/cyclotomic-crt-defect-annihilator.md)
の逆元分母や[旧 #836](https://github.com/porarrirr/yamamura-conjecture/blob/f113d3bcdac32b4afe7d4e30554255dffcfb0bce/research/strategies/harmonic-positive-moment-minors.md)
の深さ復元との違いは、上層の二列と下層の分母だけから、素数を指定せず突出分と首位の剰余類を得る点にある。
巨大な整数での逆元計算は残る。
[#897 §5](https://github.com/porarrirr/yamamura-conjecture/blob/7976cf259c6cfd41d958361c323be35058cc4b31/research/strategies/fully-split-surplus.md)
と (2a) に対しては、依然 $2V'+\log[H]_{e/H}$ を $Q$ の所要定数倍より小さくする独立な上界が要る。

## 5. 有限検算

[専用コード](../../Yamamura/Research/check_harmonic_lattice_equivalence.py) は Python 3.14.5、標準ライブラリのみ。

```sh
python3 -B Yamamura/Research/check_harmonic_lattice_equivalence.py
```

* $q=3,5,7$ の実際の $A$ で有理数の連立方程式から (6) の両積を作り、いずれも 1 となった。
  別に $p<20000$ の完全分解素数を各 372, 116, 54 個調べ、法 $p^{10}$ の直接評価から
  $e,e_0,\Delta,H,[H]_{e/H},[H]_{e_0},M$ の付値と持ち上げた首位の根を照合した。
  この範囲で上層に消滅があった素数は各 1, 0, 0 個。
* 定数項を $L(1+t)$ に動かし、指定点の深さを 1, 4, 5 にした 15 例でも同じ検査に成功。
  $(q,p)=(3,19)$ で孤立、$(3,37)$ で上層複数、$(5,101)$ で孤立、上層複数、上下両層の三種類。
  最後の型は $(a_1,a_2,b)=(1,1,1),(4,1,1),(5,1,1)$。
* 各検査で上層の消滅点 $y$ ごとに、単独の $e_y(\theta)/p^k$ の逆特性多項式
  $\prod_t(1-T e_y(t)/p^k)=A(y-T A(y)/p^k)/A(y)$ の係数も検査した。
  $k=\lfloor a_y/2\rfloor$ で全係数が整、$k+1$ では二次係数が非整となる。
  定数移動では根体の既約性は仮定せず、根全体での積を使用した。
  複数項の相殺の排除と一般の漸近評価は紙上の証明による。Lean での形式化は行っていない。
