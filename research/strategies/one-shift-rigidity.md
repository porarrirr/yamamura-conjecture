# 第2帯域で $m^2-1$ の最初の非零桁を検出する

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)・
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) 共通。
§1 の有限的な推論は [OneShiftRigidity.lean](../../Yamamura/Research/OneShiftRigidity.lean)
で検証した。§2 以降の素数供給は紙上の証明候補（`one-shift-supply`）。
主定理の適用には下記の逆数和条件がある。

## 1. 結論と有限的な推論

$F_n=1+\sum_{j=1}^n Z^j/j$ とする。$m$ は奇数、$n=m^2$。
$2p^e\le n<3p^e$ となる $e\ge1$ があり、素数 $p\ge5$ で
$\chi_p(3(2^n+1))=-1$ なら、$p$ は
[検出素数](../../Yamamura/Research/OddSquareCriterion.lean) である。
この一つで $\operatorname{disc}(F_n)$ は非平方、ガロア群は $S_n$ になる。

[先行する余因子計算 #914](https://github.com/porarrirr/yamamura-conjecture/pull/914)
は素数を与えた後の判定を扱う。
[#944 §6](https://github.com/porarrirr/yamamura-conjecture/blob/df946139b8c5a6eb5abf576ea8f33591c325f211/research/strategies/short-window-binary-rank.md)
の小さいシフト $t$ に対する篩で $t=1$ とすると、位数が $n-1$ を割る全素数で
$3(2^n+1)\equiv9$ となる。ここでは位数のうち固定素数 $r$ に属する部分を
一段だけ残す。$r$ 進付値は $m$ と共に増えてよい。

**主張。** 任意の固定素数 $r$ に対し、定数 $0<\theta<1/10$、$c,\kappa>0$
が存在する。十分大きい $X$ と任意に指定した奇数 $X\le m\le1.01X$ で
$$
 P=(\log X)^{1/3},\quad L=\log P,\quad a=v_r(n-1),\quad
 E_\theta(m)=
 \sum_{\substack{P^\theta<q\le P^{1-\theta}\\ q\ \mathrm{prime},\ q\nmid n-1}}\frac1q
$$
とする。次の二条件が成り立つとする。
$$
 E_\theta(m)<\kappa,\qquad r^a\le \exp(c\sqrt L). \tag{1}
$$
このとき **その $m$ 自身** を検出する素数 $P<p\le2P$ は
$\gg_r P/(r^a L^3)$ 個ある。素数根と合成数根を区別しない。
従って(1) の逆数和条件を満たす残余根では
$v_r(n-1)>c\sqrt L/\log r$ が必要である。任意の固定有限集合の
$r$ に対し、$\theta,c,\kappa$ のそれぞれの最小値を取れば同時に適用できる。

**有限部。** $n-1=r^i x$、$x\equiv s\bmod r$、$1\le s<r$ とする。
候補ごとに平方自由な $b$ を取り
$$
 (b,r)=1,\quad b\equiv s\bmod r,\quad z=2^{r^i b}\bmod p,\quad
 z^r=1,\qquad \chi_p(3(2z+1))=-1                         \tag{2}
$$
を課す。$b\mid n-1$ なら $x=bj$、$j\equiv1\bmod r$ となり
$2^n=2z^j=2z$ が有限体で成立する。候補素数の有限集合を $\mathcal P$ とすると
$$
 \#\{p\in\mathcal P : p\text{ は検出素数}\}
 \ \ge\ |\mathcal P|-
 \sum_{\substack{q\mid\prod_{p\in\mathcal P} b_p\\
          q\ \mathrm{prime},\ q\nmid n-1}}
       \#\{p\in\mathcal P:q\mid b_p\}.                    \tag{3}
$$
実際、除外された候補は少なくとも一つの欠落素数を含む。
同じ候補を二度数えることを許す下界である。

`Test.detects` と `Supply.many` がこの二段を証明する。
`rigidity` は $r^j\mid n-1$ を出発点とし、$j\le i<j+k$ の各非零桁について
(3) の右辺が $R$ 以上となる候補集合があれば、
$r^{j+k}\mid n-1$ または相異なる $R$ 個以上の検出素数が存在することを示す。
`residual_dvd` は残余根と $R=1$ に適用した結果である。

## 2. 固定したアーベル拡大と変動する合同式

以下、$i\ge0$（$r=2$ では $i\ge3$）、$r^i\le\exp(c\sqrt L)$、
$1\le s<r$ を任意に取る。各桁ごとに同じ定数を使う。
$p=1+ku$ と書く。次の $K,H$ は **$i$ に依存しない**。
Frobenius は算術的 Frobenius とする。

### 奇素数 $r$

$\zeta=\zeta_r$、$K=\mathbb Q(\zeta)$、
$U=3(1+2\zeta)$ と置き
$$
 H=K(2^{1/r},\sqrt U),\qquad
 k=2r^{i+1},\quad b=2u,\quad M=4r^{i+2}.
$$
$p$ は次の法 $M$ の一つの既約剰余類に取る。
$$
 p\equiv3\bmod4,\qquad p\equiv1+s r^{i+1}\bmod r^{i+2}.
$$
従って $u$ は奇数、$b\equiv s\bmod r$。$p$ 上の次数1の素イデアルで
$2^{1/r}\mapsto\zeta 2^{1/r}$、$\sqrt U\mapsto-\sqrt U$ となる
$H/K$ の Frobenius を要求する。この素イデアルで
$2^{(p-1)/r}=\zeta$ かつ $\chi_p(3(1+2\zeta))=-1$ となる。
これで (2) の冪と符号が決まる。共役な $\zeta$ を独立に選んではいない。

この指定が全ての上記合同式と両立することを示す。まず
$2^{1/r}$ は実数体 $\mathbb Q(2^{1/r})$ に非実共役があるので
$\mathbb Q^{\rm ab}$ に属さない。さらに
$$
 N_{K/\mathbb Q}U=3^{r-2}(2^r+1)\equiv3\bmod 4 .
$$
これは正で奇数であり、平方自由部分も $3\bmod4$ である。
従ってその平方根を添加した二次体は 2 で分岐し、2 で不分岐の $K$ には入らない。
もし $\sqrt U$ が $\mathbb Q^{\rm ab}$ に入れば
$K(\sqrt U)/\mathbb Q$ はガロア拡大であり、全ての共役の平方類は
$K$ 上で同じになる。共役の個数 $r-1$ が偶数なのでノルムが $K$ の平方となり矛盾する。
この議論は $r=3$ を含む。

従って $H/K$ は互いに素な次数 $r,2$ の巡回拡大の合成で
$H\cap\mathbb Q^{\rm ab}=K$。実際、非自明な中間体なら一方の素次数部分体を含む。
特に両方の作用を同時に指定できる。

### $r=2$

$K=\mathbb Q(\zeta_8)$、$H=K(2^{1/4})$ とする。
$\sqrt2\in K$ かつ $2^{1/4}\notin\mathbb Q^{\rm ab}$ なので、
$[H:K]=2$、$H\cap\mathbb Q^{\rm ab}=K$。
$$
 k=2^{i+2},\quad b=u,\quad M=6k,\qquad
 p\equiv1+k\bmod 2k,\qquad p\equiv2\bmod3 .
$$
$u$ は奇数で $s=1$。非自明な Frobenius を指定すると
$z=2^{(p-1)/4}=-1$。種は $-3$ であり $p\equiv2\bmod3$ より非平方である。

両場合で指定した剰余類を $a_0\bmod M$、指定した元を
$\tau\in\operatorname{Gal}(H/K)$ とする。法 $M$ は $K$ の導手の倍数で
$a_0$ は $K$ に自明に作用する。$M\asymp_r k\asymp_r r^i$ で、
$M$ の素因数は固定されている。

## 3. 素数分布の補題

$T=\log(X^2/(5/2))$ と置く。
$\psi$ を $(-1/20,1/20)$ 内に台を持つ非負の固定滑らかな関数とし
$$
 W(y)=\sum_{e\in\mathbb Z}\psi\big(L(T/\log y-e)\big),\qquad
 \beta=L^{-1}\int_{\mathbb R}\psi .
$$
$P<y\le2P$ で $W(y)>0$ ならある $e\ge1$ で
$|T-e\log y|<0.1$ なので $2y^e<X^2\le m^2<3y^e$。
$W$ には後で異なる上下の関数を使う。

$A(p)$ を、$K$ のノルム $p$ の素イデアルのうち $H/K$ で不分岐で
Frobenius が $\tau$ のものの個数とする。特に $0\le A(p)\le d=[K:\mathbb Q]$。
固定した $H/K$ に対し十分小さい $c,\nu>0$ を取ると、任意の固定 $B>0$ について
$$
 \sum_{\substack{v\le P^\nu\\(v,M)=1}}
 \left|\sum_{\substack{P<p\le2P\\p\equiv a_0\ (M),\ p\equiv1\ (v)}}
 A(p)W(p)\log p
 -\frac{d\,\beta P}{[H:K]\varphi(M)\varphi(v)}\right|
 \ll_{B,r,\psi}\frac P{M L^B}.                            \tag{4}
$$
ここで $p$ は有理素数。$K,H$ を固定したまま $M\ll_r\exp(c\sqrt L)$
を許す点と、右辺に $1/M$ が付く点が必要である。

証明を以下に記す。$W$ の零周波数には §4、他の周波数には §5 を使う。
$H/K$ の指標直交性により各有限位数の Hecke 指標 $\omega$ に帰着できる。
固定の導手と互いに素でないイデアルでは指標を零とする。
素イデアルの冪と剰余次数 $>1$ の項を加えて
$\Lambda_K(\mathfrak a)\omega(\mathfrak a)$ の和にしても、
各法で $O_r(P^{1/2}L^2)$ の誤差である。実際、これらの項の下にある有理素数は
$\sqrt{2P}$ 以下である。$N$ は絶対ノルム、$\Lambda_K$ はイデアル上の
von Mangoldt 関数とする。

### 共通の分解

$Y=P^{1/8}$ でイデアルをノルムにより切り、畳み込みで
$$
 \Lambda_K=\mu_{\le Y}*\log N+(\Lambda_K)_{\le Y}
 -\mu_{\le Y}*1*(\Lambda_K)_{\le Y}
 +\mu_{>Y}*(1*(\Lambda_K)_{>Y})
$$
と分解する。これは $1*\Lambda_K=\log N$、$\mu*1$ が単位元であることから従う。
第2項は消える。第1・第3項は短い側が $P^{1/4}$ 以下で、長い側は
係数 $1$ または $\log N$ の和である（I 型）。
最後の項では両変数とも $Y$ を超える（II 型）。
ノルム $j$ のイデアルは高々 $\tau_d(j)$ 個である。
各有理素数上の素イデアルの剰余次数を全て 1 に替えた Euler 因子でこの上界を得る。
従って指標を掛けてノルムごとにまとめた係数は $O(L\tau_d(j))$、
長さ $J$ の二進区間でその二乗和は $\ll J L^{O_d(1)}$。
ここで $\tau_d(j)^2\le\tau_{d^2}(j)$ は二つの分解を行和・列和に持つ
非負整数行列を各素数の指数ごとに作れば分かる。

I 型で用いるイデアルの和の取り方も共通である。
各イデアル類の逆類に、$\omega$ の固定導手と互いに素な整イデアル $\mathfrak c$ を固定する。
$\mathfrak a=(z)\mathfrak c^{-1}$、$0\ne z\in\mathfrak c$ を単数倍を除き動かす。
$N\mathfrak a\asymp V$ なら、スケール $N_0=V^{1/d}$ で割った後の $z$ が
全ての無限素点で零から離れた固定コンパクト集合上にあるようにできる。
実際、各埋め込みの絶対値の対数からその平均を引いた空間で、
単数の対数格子の基本領域を覆う滑らかな非負の台付き関数を取り、
格子移動の総和で割って 1 の分割とする。さらに 1 の冪根の個数で割る。
これで各イデアルの総重みは 1、スケールを戻した一次微分は $O(N_0^{-1})$ となる。
$\omega((z)\mathfrak c^{-1})$ は固定格子を法とする周期関数である。
加えて導手 $D$ の Dirichlet 指標 $\chi(N\mathfrak a)$ を掛けた場合も
$\mathfrak c$ の固定基底で周期は座標ごとに $O_K(D)$ の共通整数に取れる。
実際、$N\mathfrak a=|N_{K/\mathbb Q}z|/N\mathfrak c$ であり、
$D\,N\mathfrak c$ の倍数を周期に使える。ここで $K$ は全虚なのでノルムは正である。

## 4. 零周波数と固定素数の大きな冪

法 $Mv$ の Dirichlet 指標で展開し、誘導元の原始指標を $\chi$ とする。
$D=\operatorname{cond}\chi=fg$、$f\mid M,\ g\mid v$。
イデアル上の積指標を $\eta=\omega\cdot(\chi\circ N)$ と書く。
誘導で失う項は各指標につき $O_r(L^2)$（法を割る素数上の冪）である。

$H\cap\mathbb Q^{\rm ab}=K$ より、$\eta$ が自明なのは
$\omega=1$ かつ $\chi$ が $\operatorname{Gal}(K/\mathbb Q)$ を経由する場合に限る。
この $d$ 個の指標は指定した剰余類上で全て 1 であり、固定体 $K$ の
素イデアル定理から (4) の主項を得る。残りについて
$$
 S(\chi)=\sum_{P<N\mathfrak a\le2P}\Lambda_K(\mathfrak a)\eta(\mathfrak a)
$$
を評価する。各原始指標の係数の絶対値を全 $v$ で合計すると
$$
 \sum_{g\mid v,\ v\le P^\nu,\ (v,M)=1}\frac1{\varphi(Mv)}
 \ll_r\frac{L^2}{Mg}.                                    \tag{5}
$$
$\varphi(gw)\ge\varphi(g)\varphi(w)$、
$\sum_{w\le t}1/\varphi(w)\ll\log(2t)$ と $g/\varphi(g)\ll L$ を使った。

**平均評価。** $\nu$ を $d$ に応じて十分小さく取れば、ある固定 $C_d$ で
$$
 \sum_{D\le P^{2\nu}}\ \sum_{\chi\bmod D}^{*}
       \mathbf1_{\eta\ne1}\,|S(\chi)|\ll_r P L^{C_d}.             \tag{6}
$$
星印は原始指標を表し、自明な積指標を除く。
I 型の長い側で $V\gg P^{3/4}$。上記の各周期格子剰余類で、
滑らかな重みを付けた格子点数を積分で置き換える。ノルムでの部分区間切断も許す。
周期を $t\ll_r D$ とすると剰余類ごとの誤差は
$O_r((N_0/t)^{d-1})$ である。スケール後の境界はコンパクト集合で
ノルムの勾配が消えないレベル面なので、境界を横切る小立方体の個数はこの範囲で、
内部では一次微分を用いればよい。$t\le N_0$ としている。
全ての類で合わせると、長い側の任意の部分区間 $(V_1,V_2]$ 上で
$$
 \sum_{V_1<N\mathfrak a\le V_2}\eta(\mathfrak a)
 = C(\eta)(V_2-V_1)+O_r(D V^{1-1/d}).
$$
主項が体積に比例するのは重みが動径方向に一定だからである。
固定した各 $\eta\ne1$ で $C(\eta)=0$。
実際、二進区間を足し部分和分すると $C(\eta)$ は $L(s,\eta)$ の $s=1$ での
留数であり、非自明な Hecke 指標では正則である。これは係数が厳密に零という
議論で、誤差の一様性には格子評価を使う。対数重みを部分和分で戻し、
短い側を足すと各指標の I 型は $\ll_r D P^{1-3/(4d)}L^{O_d(1)}$。
指標を全て足しても $6\nu<3/(4d)$ なら十分である。

II 型はノルムの二変数 $m\asymp U,\ j\asymp J$、$UJ\asymp P$ とする。
積の範囲を分離して Cauchy–Schwarz と
[乗法的大篩](https://arxiv.org/pdf/1201.6007#page=12) を使うと、
各ブロックの全原始指標での絶対値和は
$$
 \ll L^{O_d(1)}\big((U+P^{4\nu})U(J+P^{4\nu})J\big)^{1/2}.
$$
範囲分離には $mj\le y$ の境界を $\lfloor y\rfloor+1/2$ に移して
実部 $1/L$、高さ $P^5$ の打ち切り Perron 積分を使える。
境界と各積の対数距離は $\gg1/P$ なので各項の誤差は $O(P^{-4})$、
積分の絶対重みは $O(L)$。各高さで係数の二乗和の上界は不変である。
$4\nu<1/8$ とすれば全ブロックを合わせて (6) となる。

**小さい $g$。** (5),(6) より $g>L^{B'}$ は $B'>B+C_d+4$ として済む。
$g\le L^{B'}$ では以下の二つを区別する。

* $\eta$ が実指標なら、分離性から $\chi^2$ は
  $\operatorname{Gal}(K/\mathbb Q)$ を経由する。よって $f\ll_r 1$。
  実際、固定した素数で二乗して消える指標の導手指数は奇素数で高々 1、
  2 で高々 3 であり、固定の高次単数部分群に制限しても指数の増分は有界である。
  従って $D\ll_r L^{B'}$ であり、非自明な $\eta$ に
  [E. Smith, Proposition 1](https://arxiv.org/pdf/1201.6007#page=6)
  の Siegel–Walfisz 評価を使える。$D=1$ は固定指標である。
* 非実指標にはある $c_0,c_1>0$ で、$D\le\exp(c_0\sqrt L)$ なら
  $S(\chi)\ll_r P\exp(-c_1\sqrt L)$ が使える。
  これは同論文の Lemma 1 と Proposition 1 の証明 (11)–(13) の非実の場合である。
  積指標の導手の絶対ノルムは $\ll_r D^d$ であり、
  $c_0$ を小さくして解析導手の有限部分の対数を $\sqrt L/2$ 以下に取る。
  高さ $\exp(\sqrt L/(2d))$ まで零点の実部は $1-c'/\sqrt L$ 以下で、
  例外実零点の項は無い。従って明示公式の打切りと零点和で上記の節約を得る。
  ここで用いるのは固定体上の一次元指標の評価であり、
  交わりのある円分体への拡大でも制限した積指標自体に適用する。

$c<\min(c_0,c_1)/10$ とする。$g\le L^{B'}$ の全指標数は
$\ll_r M^2 L^{2B'}$ であり、実指標の場合は固定冪の $L$ 個で済む。
(5) によりいずれも (4) の誤差に入る。この段階で閾値の有効性は失われる。

## 5. 帯域を指定する振動項

$e(t)=\exp(2\pi\mathrm i t)$ と書く。$W$ の Fourier 係数は
$L^{-1}\widehat\psi(h/L)$ なので絶対値和は $O(1)$、
$|h|>P$ の尾は $O(P^{-5})$ である。
$1\le |h|\le P$、実数 $\alpha$ に一様にある $\sigma>0$ で
$$
 \sum_{P<N\mathfrak a\le2P}\Lambda_K(\mathfrak a)\omega(\mathfrak a)
 e\left(\frac{hT}{\log N\mathfrak a}+\alpha N\mathfrak a\right)
 \ll_r P^{1-\sigma}                                       \tag{7}
$$
を示す。合同条件を加法指標の平均で挿入し、$\nu<\sigma/2$ に縮めると
(4) が従う。ここで $V_h=|h|T/L^2$ は $P^{5/2}\le V_h\le P^4$ の範囲にある。

使うのは [#829 §3](https://github.com/porarrirr/yamamura-conjecture/blob/83f23073a0a779e4005d24ae62540c429ff21cf0/research/strategies/sublog-root-windows.md)
の微分評価である。固定の $j\ge2$、$0<\epsilon<1/2$ に対し、
長さ $O(B_0)$ の区間で $|f^{(j)}|\asymp V_0/B_0^j$、
$B_0^\epsilon\le V_0\le B_0^{j-\epsilon}$ ならば
$\sum e(f(t))\ll B_0^{1-\delta}$ となる $\delta>0$ がある。
部分区間にも一様である。実際 $j=2$ の第二微分評価
$\ll\sqrt{V_0}+B_0/\sqrt{V_0}$ から、
$V_0=B_0^w$ に対し $B_0^{\max(1-w/2,\epsilon/4)}$ までの差分を取って帰納する。
最初の $B_0^{-\epsilon/8}$ の割合を自明評価すれば、残る各差分の
第 $j-1$ 微分のパラメータは $V_0$ にシフトを掛け $B_0$ で割った量と同程度で、
$B_0^{\epsilon/4}$ から $B_0^{j-1-\epsilon/4}$ の間に入る。

**I 型。** §3 の長い側を $N_0=V^{1/d}$ でスケールすると
$N_0\gg P^{3/(4d)}$。ノルムの部分区間は固定コンパクト領域で切ってよい。
短い側のノルムを $t$ とし、スケール後の変数 $w=z/N_0$ に対し
$B(w)=N_{K/\mathbb Q}w/N\mathfrak c$ と置く。対数の引数は $tV B(w)$、
$tV\asymp P$ である。$j=12d+2$ を固定する。
どの点 $w_0$ でも方向 $w_0$ で
$$
 \left.\frac{d^j}{du^j}\log B(w_0+u w_0)\right|_{u=0}
 =d(-1)^{j-1}(j-1)!\ne0 .
$$
有理格子方向で近似し、有限被覆と滑らかな分割で、各小球に一つの固定格子方向を取れる。
その方向の $j$ 階微分は小球全体で絶対値が上下から固定正定数で挟まれる。
従って $1/\log(tV B(w))$ の同じ微分は
$-L^{-2}$ 倍の $\log B(w)$ の微分に $O_r(L^{-3})$ を加えたものになる。
加法位相は次数 $d$ の多項式なので消える。$\omega$ の固定周期を先に分けてから
この方向に平行な格子直線を取れば、各直線上のパラメータは
$B_0=N_0,\ V_0=V_h$ であり微分評価が使える。
直線は $O(N_0^{d-1})$ 本、ノルム切断後の区間数は次数により有界である。
滑らかな重みと対数は部分和分で処理できる。
よって長い側の和は $O_r(V P^{-\delta'})$、ある $\delta'>0$ となる。
短い側の係数を絶対値で足しても対数冪の損失だけで済む。

**II 型。** ノルムをまとめ、大きい側を $m\asymp U$、
小さい側を $j\asymp J$ とする。$U\gg\sqrt P,\ J\gg P^{1/8}$。
$m$ について Cauchy–Schwarz を使い、$j,j'$ の対で展開すると
$m$ の和に係数は残らない。対角項は二乗後 $O(U^2 J L^{O_d(1)})$。
非対角項の位相
$$
 hT\left(\frac1{\log(mj)}-\frac1{\log(mj')}\right)+\alpha m(j-j')
$$
の固定次数 $l\ge2$ の $m$ 微分は、絶対値が
$\asymp_l U^{-l}V_h|j-j'|/(JL)$ である。
実際、$1/\log(mj)$ の $l$ 階微分は $(-1)^l m^{-l}Q_l(\log(mj))$、
$Q_1(v)=v^{-2}$、$Q_{l+1}=l Q_l-Q'_l$ であり $-Q'_l(v)\asymp_l v^{-3}$。
二つの積の範囲を同時に満たす $m$ は一つの区間である。
$l=12$ なら微分評価により和は $O(U^{1-\delta})$。
二乗後の非対角項は $O(U^{2-\delta}J^2 L^{O_d(1)})$。これで (7) を得る。

後の上界篩のため、任意の固定 $\lambda>0$、$t\le P^{1-\lambda}$ について
ある $\rho_\lambda>0$ で
$$
 \sum_{\substack{P<y\le2P\\y\equiv a\ (t)}}W(y)
 =\frac{\beta P}t+O_\lambda(P^{1-\rho_\lambda}/t)           \tag{8}
$$
も成り立つ。整数 $y=a+tj$ で微分評価に $B_0=P/t$、
$V_0=V_h$、微分次数 $>6/\lambda$ を使えばよい。

## 6. 余因子の篩と欠落の費用

実際の選択では $\|T/\log p\|\le 1/(40L)$ を使う（$\|\cdot\|$ は最近整数までの距離）。
(4) に対しこの区間の滑らかな下側近似を取り、(8) では上側近似を取る。
どちらも §3 の台に収まり、$\beta\asymp1/L$ となる。

使う篩の精度を述べておく。各素数 $\ell\le z$ で局所密度 $g(\ell)<1$ が
$1/(\ell-1),1/\ell,2/\ell$ のいずれかで、適宜 2 などを除く。
同時禁止事象の重みが平方自由な法 $v$ に対し
$Y_0\prod_{\ell\mid v}g(\ell)+E_v$ なら、残る重みは
$Y_0\prod(1-g(\ell))$ の定数倍の上下界と
$O((1+\log\log z)\sum_{v\le z^{C_0}} |E_v|)$ の誤差を持つ。
ここで $C_0$ は絶対定数である。
実際、$z^{2^{-j-1}}<\ell\le z^{2^{-j}}$ ごとに
包除を偶数次 $2(j+B_0)$ とその一つ下で止め、上界 $U_j$、下界 $L_j$ を得る。
全体は $\prod U_j$ と
$\prod U_j-\sum_j(U_j-L_j)\prod_{h\ne j}U_h$ で挟める。
独立な主項では各群の積の下界は正の定数、密度和はある定数 $C$ 以下なので、
差の平均は $C^{2(j+B_0)}/(2(j+B_0))!$ 以下。
固定 $B_0$ を大きくすれば相対誤差の総和は $1/4$ 以下となる。
展開の法は $C_0=\sum_j2(j+B_0)2^{-j}$ で十分である。

$z=P^\theta$、$C_0\theta<\nu/2$ とする。
$p=1+ku$ で $u$ が $z$ 以下の素因数を持たないよう篩う。
$\ell\mid M$ は §2 で既に除いた。残る $\ell$ での禁止条件は
$p\equiv1\bmod\ell$ なので (4) の主項の局所密度は $1/(\ell-1)$。
Mertens の積評価より、$\log p$ と素イデアルの重複を取り除いた有理素数の個数は
$$
 \ge c_r\, P/(k\theta L^3),                              \tag{9}
$$
十分大きい $P$ で $c_r>0$ は $\theta$ に依存しない。
ここから次の順で候補を除く。

1. $u$ 自身が素数の場合は $u,1+ku$ の二つを篩う。
   $u\asymp P/k$、$k=P^{o(1)}$ であり、(8) を法 $kv$ に適用する。
   $\ell\nmid k$ なら二つの異なる禁止類、$\ell\mid k$ なら一つである。
   除外する小素数は固定であり、$P^{1/(4C_0)}$ まで篩えば
   $\ll_r P/(kL^3)$ 個。誤差は (8) の $1/v$ と
   $\sum_{v\le P}2^{\omega(v)}/v\ll L^2$ により吸収される。
   ここで $\omega(v)$ は異なる素因数の個数である。
   この上界の定数は $\theta$ に依存しないので、$\theta$ を小さく選び (9) の
   $1/4$ 以下にする。
2. $u$ が平方自由でない場合は $\sum_{h>z}2P/(kh^2)\ll P/(kz)$ 個。
   残った $u$ は合成数で $u<P$ なので、その全ての素因数は
   $(P^\theta,P^{1-\theta}]$ にある。奇素数 $r$ の場合も $u$ は奇数なので
   $b=2u$ は平方自由である。
3. 指定した一つの欠落素数 $q$ に対して $u=qv'$ と書く。
   $v',1+kqv'$ を $P^\xi$ まで篩う。$0<\xi<\theta/(4C_0)$ とすれば、
   篩の法 $v$ で $kqv\le P^{1-\theta/2}$ だから (8) が使える。
   $q>P^\theta$ より禁止類の衝突は固定した $\ell\mid k$ に限る。
   よって $q$ を使う候補数は一様に $\ll_{r,\theta}P/(kqL^3)$。
   $2\mid n-1$ なので $b=2u$ の 2 には費用が発生しない。

以上から (3) で差し引く総数は $\ll_{r,\theta} E_\theta(m)P/(kL^3)$。
$\kappa$ を十分小さく固定すると (9) の半分以上が残る。
$i=a$ として (1) の結論を得る。どの段階でも $q$ ごとの欠落や
別々の $p$ での符号の独立性を仮定していない。

## 7. 適用範囲の両側

**素数根でも条件は実現する。** 大きな $X$ を指定し、上記 $r^i$ の範囲で
奇素数なら $i\ge1$、2 なら $i\ge3$ とする。
奇素数では $m\equiv1+r^i\bmod r^{i+1}$、2 では
$m\equiv1+2^{i-1}\bmod 2^i$ として $v_r(m^2-1)=i$ を指定できる。
さらに $(P^\theta,P^{1-\theta}]$ 内の全素数 $q$ で $m\equiv1\bmod q$
を要求する。合成法 $Q$ は $\log Q=O_r(P^{1-\theta}+\sqrt L)=o(\sqrt{\log X})$。
以下の理由で、必要なら一つだけ $q$ の条件を落とせば
$[X,1.01X]$ 内に $X^{1-o(1)}$ 個の素数根を得る。

実際、[Landau–Page の定理](https://link.springer.com/article/10.1007/s40993-017-0083-9)
を導手 $\le\exp(\sqrt{\log X})$ に使う。
$1-c'/\sqrt{\log X}$ より大きい例外零点を持つ原始実指標は高々一つ。
その導手が $Q$ を割る場合は、導手を割る上記 $q$ を一つ除く。
導手が $r$ の冪だけなら実原始指標の候補は固定有限個なので
十分大きい $X$ でこの場合は起こらない。残る法では非主指標の
滑らかな素数和は $O(X\exp(-c''\sqrt{\log X}))$ である。
これは [ETH の講義ノート、第11章、式 (11.5)–(11.7)](https://metaphor.ethz.ch/x/2018/hs/401-3100-68L/IANTnotes2018.pdf#page=82)
の明示公式で、例外実零点があっても上記の閾値以下ならその項を誤差に含めた形である。
$(1,1.01)$ に台を持つ固定の非負の滑らかな重みを使い、主項と比較すればよい。
欠落しても費用は $P^{-\theta}$ 以下である。合成数根では、$r$ と異なる固定奇素数の
倍数という条件を加えて中国剰余定理だけで同じ個数を得る。
例えば $X=\sqrt{(8/5)2^h}$ なら区間全体が厳密な第3四分位に入る。

**残る場合。** 逆数和が大きい根も、$r$ 進付値が高すぎる根も一般には扱えない。
後者は合同式上の実際の制約である。例えば上の区間で
$m\equiv1\bmod \operatorname{lcm}(1,\ldots,\lfloor2P\rfloor)$ と選べる。
法の対数は $O(P)=o(\log X)$ で、このとき $E_\theta(m)=0$ だが
全素数 $5\le p\le2P$ で $2^{m^2}\equiv2\bmod p$ となる。
(1) の二条件のうち逆数和だけからこの範囲の検出を結論することはできない。
これらが残余根であるとも、判別式が平方であるとも主張しない。

## 8. 有限検算

[検算コード](../../Yamamura/Research/check_one_shift_rigidity.py) は
$X=319\cdot 2^{4096}$、$p\le50\,000\,000$ とし、§2 の $u$ を
$13\le q\le2003$ の 299 素数から少なくとも二つ取った平方自由積に限る。
この表は (1) の漸近的パラメータとは別である。
$r=2,3,5,7$ に対しそれぞれ $i=3,\ldots,6$、$0,\ldots,3$、
$0,\ldots,2$、$0,1$ の全非零桁、計 36 組で (2) と共通帯域を検査した。
候補は合計 1,276 件。299 素数のうち $13,17,19$ 以外がすべて
$m^2-1$ を割れば、(3) の右辺は **全36組で少なくとも 2** となる。
従ってこの区間の奇数根について、上記整除条件の下で
$2^7 3^4 5^3 7^2=63\,504\,000$ が $m^2-1$ を割らないなら検出できる。
これは表を使う紙上の系で、表の値そのものは Lean に読み込んでいない。

さらに各 $q$ ごとに $m\equiv\pm1$ を交互に指定した根と、
うち $13,17,19$ を剰余 0 に変えた根を一つずつ生成した。
いずれも 11 の倍数で、桁は $(r,i,s)=(2,5,1),(3,2,2),(5,1,2),(7,1,2)$。
候補中 $b\mid m^2-1$ のもの全てで実際の $2^{m^2}\bmod p$ を直接照合し、
異なる検出素数を順に 73 個、52 個得た。
後者の $(2,5,1)$ では 30 個中の欠落費用は 9、実際の残数は 23 であり、
同一候補を複数回引き得る差も確認できる。

Python 3.12.16、Lean 4.36.0、指定 Mathlib での再現手順。

~~~sh
lake exe cache get
python3 Yamamura/Research/check_one_shift_rigidity.py
lake build Yamamura.Research.OneShiftRigidity
lake env leanchecker --verbose Yamamura.Research.OneShiftRigidity
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/one-shift.json
~~~
