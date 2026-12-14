# 孤立点がない定数項の個数と、第一帯域を係数ごと保つ二点模型

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) の `odd-prime-witness` に関する紙上の部分結果。
[前稿 §1](harmonic-auxiliary-polynomial.md) の $M_0>1$ だけを問題にする。
**指定された定数項 1 について全称証明は得ていない。** 成果は次の二つ。

* 実際の調和係数を全て使うと、定数項を動かした区間で孤立点がない例外を数えられる。
  特に、長さ $\lfloor n^2/\log n\rfloor$ の任意の整数区間で $O(n)$ 個を除き、孤立点がないなら
  質量の大半は「伴う点があるのに、一点だけが突出して深い」完全分解素数に集中する。
  さらに長い区間では突出も含めて例外を抑えられる。
* 十分大きい全ての奇素数 $q$ で、次数、両端、高さの主項、第一帯域の**係数ごと**の合同を保ち、
  下層での停留条件、または上から下への厳密な原始根移送を課しても、
  $M_0=1$ かつ $\log U\sim n^2$ が可能である。二つの条件は別々の代表に課す。
  消滅は異なる親の二点で、突出が全くない。従って突出だけを排除しても不十分。

## 1. 固定した定数項で何を上から抑えればよいか

$q$ は奇素数、$n=q^2$, $d=n-q$, $\Phi=\Phi_n$, $G=\Phi\Phi_q$,
$L=\operatorname{lcm}(1,\ldots,n)$ とする。
$$
 h(X)=\sum_{j=1}^n X^j/j,\qquad A_t=L(t+h),\qquad A=A_1,\quad A_t'=LG .
$$
$R_e(t)=|\operatorname{Res}(\Phi_e,A_t)|$、$P_t(T)=\operatorname{Res}(\Phi,A_t+T)$。
$R_n(t)$ から $L R_q(t)P_t'(0)$ を割る素数を全深さで除いて $M_0(t)$ を作る。
$\Omega=\mu_n\setminus\{1\}$ のうち位数 $n$ を上層、位数 $q$ を下層と呼ぶ。
$p>n$ では非分岐拡大に全根を取り $v_p(p)=1$ とする。
$M_0$ に残るのは上層の消滅点が幾何的に一つで下層に皆無の素数の全寄与である。
積の一次係数の展開で分かり、その点は Frobenius 固定だから $p\equiv1\bmod n$。

$p>n$ ごとに上層の深さ $v_p(A_t(y))$ を $a_1\ge a_2\ge\cdots$ とし、下層の最大を $b$ とする。
$$
 g_p=(a_1-\max(a_2,b))_+,\qquad
 J(t)=\sum_{p>n,\ \max(a_2,b)>0}g_p\log p,\qquad
 D(t)=\sum_{p>n}(\sum_i a_i-g_p)\log p .
$$
$g_p>0$ ならやはり完全分解する。$D$ は二番手までで切った部分で、
$$
 \log R_n(t)=\sum_{p\le n}v_p(R_n(t))\log p+D(t)+J(t)+\log M_0(t).   \tag{1}
$$
異なる上層点だけの寄与 $V(t)=\sum_{p\equiv1\bmod n}\sum_{i\ge2}a_i\log p$ を取ると、
完全分解部分 $D_*$ は
$$
 V(t)\le D_*(t)\le 2V(t)+\log R_q(t).
$$
実際一番手のうち残る部分は $\min(a_1,\max(a_2,b))\le a_2+b$。

以下 $t=1$ では引数を省く。
[#897 §5](https://github.com/porarrirr/yamamura-conjecture/blob/7976cf259c6cfd41d958361c323be35058cc4b31/research/strategies/fully-split-surplus.md)
の $E_e$ は主イデアルから複素共役との gcd を除いたノルム、
星は $p\equiv1\bmod n$ に限る操作、$U=(E_n)_*/\gcd((E_n)_*,(E_q)_*)$。
$B=2^{\omega(q-1)-1}$、$c=1/6$（$q-1$ に 5 以上の素因数があれば $1/4$）として
$$
 (c-o(1))n^2/B\le\log U\le \log M_0+2V+J+O(n^{3/2}).             \tag{2}
$$
下層の浅い点が一つあるだけでも $M_0$ からは全て消える。例えば上層一つ深さ $r$、
下層一つ深さ 1、逆元で消滅なしなら $U$ に $r-1$、$J$ に $(r-1)\log p$ が残る。
異なる上層二点で逆元でなく深さ $r,1$、下層なしなら $U$ に $r+1$ が残る。

**二種類の寄与。** $V$ は他の上層点が実際に負担する深さである。
$J$ は同一素数で相手が負担しない部分で、相手の深さが正という情報だけを使う。
例えば $a_1\le k\max(a_2,b)$ が全ての非孤立消滅で成立すれば
$\log U\le\log M_0+(k+1)V+k\log R_q$。
一般には (2) の $2V+J$ の上界を $c n^2/B$ より固定割合だけ小さくできればよい。
#897 §4 の切断に合わせ、$X=n^{7/3-\epsilon}$, $0<\epsilon<4/3$ とし
各 $a_i$ を $(a_i-\lfloor X/p\rfloor)_+$ に置き換えて $V$ を作っても (2) は成立する。
減少分は [#430](https://github.com/porarrirr/yamamura-conjecture/pull/430) の点数上界により
$\ll X n^{-1/3}\log X(1+\log(X/n))=o(n^2/B)$。$J$ の和の条件は常に**切断前**のままにする。

**順位を使うと上位の切断を $n^{3-o(1)}$ に上げられる。**
ここでは $0<\epsilon<1/2$ を固定し、$Z=n^{3-\epsilon}$、$\lambda=n^{1/2-\epsilon}$ とする。
実際の $t=1$ に対して (2) の $V,J$ を同時に次で置換できる。
$$
\begin{aligned}
 V'&=\sum_{p\equiv1\bmod n}\sum_{i\ge2}
 \left(a_i-\lfloor X/p\rfloor-\lfloor Z/(ip)\rfloor-\lambda b/i\right)_+\log p,\\
 J'&=\sum_{p\equiv1\bmod n,\ \max(a_2,b)>0}
 \left(g_p-\lfloor Z/p\rfloor-\lambda b\right)_+\log p .
\end{aligned}
$$
正確には
$$
 \log M_0+2V'+J'\ \ge\ (c-o(1))n^2/B .                       \tag{2a}
$$
実際 $H_d=\sum_{i=1}^d1/i$ とすると、追加で捨てた量は定数倍までで
$$
 H_d\left(Z\sum_{\substack{p\le Z\\p\equiv1\bmod n}}\frac{\log p}{p}
             +\lambda\log R_q\right)
 \ll H_d\left((Z/n)\log Z\,(1+\log(Z/n))+\lambda n^{3/2}\right)
 =o(n^2/B).
$$
素数の和は整数 $1+jn$ に広げた。$B=n^{o(1)}$ を使った。
$X$ の項を省く版は #430 の点数上界を全く要しない。
また $Z,\lambda$ はそれぞれ $n^3/(B\log^4 n),q/(B\log^2 n)$ としてもよい。

従って $M_0=1$ なら、次の少なくとも一方が必要である。

* 上層に $i\ge2$ 個の点が少なくとも深さ $a_i$ で消え、
  $p i a_i>Z$ かつ $i a_i>\lambda b$。特に二点だけなら $2pa_2>Z$。
* 伴う点があり、一番手の突出が $p g_p>Z$ かつ $g_p>\lambda b$。

さらに (2a) はその超過分の総量を要求する。例えば完全分解素数ごとに上層二点以下で、
全ての非孤立素数が $p\le n^{3-2\epsilon}$、全上層深さが $n^{\epsilon}/3$ 以下なら、
十分大きい $q$ で孤立点が存在する。これは孤立を仮定せず、二点のうち一方だけが
非常に深い場合を別に扱う条件付きの帰結である。第一の場合の順位による改善が
一律の $X$ を上回るのは $i<n^{2/3}$ の範囲である。

## 2. 定数項の区間に関する二段階の定理

任意の連続する $T$ 個の整数の集合 $I$ について、絶対定数で
$$
 \sum_{t\in I}D(t)\ll n^3+Tn\log n .                         \tag{3}
$$
またある $I_0\subset I$, $|I_0|\ll n$ について
$$
 \sum_{t\in I\setminus I_0}\sum_{p\le n}v_p(R_n(t))\log p\ll Tn\log n.       \tag{4}
$$
さらに $|I_1|\ll n^3/\log n$ の例外を許せば
$$
 \sum_{t\in I\setminus I_1}\log(R_n(t)/M_0(t))\ll Tn\log n.       \tag{5}
$$
区間の位置に依存しない。実際の両層の調和係数と微分恒等式を保ち、全ての $p\mid L$ で
$A_t\equiv A\bmod p^{v_p(L)}$ のまま動かした主張である。

**証明。** $y\in\Omega$ で
$$
 h(y)=\int_0^1 (1-u^n)\frac{y}{1-uy}\,du .
$$
これは幾何級数を積分した式で、微分 $h'=G$ に対応する。
実部の被積分関数は $0<u<1$ で $\Re y$ の狭義増加関数、
虚部は $\Im y$ と同符号で絶対値の積分は $|\Im y|/8$ 以上。
従って全値は異なり（[旧 #495](https://github.com/porarrirr/yamamura-conjecture/blob/a4a7f4efe2966cc50fe1f57c0e959609527a8a39/research/strategies/morse-constant-shift-tree.md)）、
奇数 $n$ なので一様に
$$
 \log R_n(t)\ge d(\log L-O(\log n))=(1-o(1))n^2 .
$$
また
$$
 \mathcal D=\left|\prod_{\{y,z\}\subset\Omega,\ y\ne z}
                  (A(y)-A(z))^2\right|\in\mathbb Z_{>0},
 \qquad \log\mathcal D\le(n-1)(n-2)\log(2L\textstyle\sum_{j\le n}1/j)=O(n^3).
$$
$p>n$、上層 $y$ に対し $m_{p,y}=\max_{z\in\Omega\setminus\{y\}}v_p(A(y)-A(z))$ とする。
$\sum_{p,y}m_{p,y}\log p\le\log\mathcal D$ は順序対で数えればよい。
**差の積は区間全体で一度だけ使う。** $r=v_p(A_t(y))$ とすると、
$$
 D(t)=\sum_{p>n,y\ {\rm upper}}\min(r,m_{p,y})\log p .
$$
実際 $r$ が他の全深さより大きければ $m_{p,y}$ は他の最大値であり、
それ以外なら $m_{p,y}\ge r$。$r\ge j$ の整数は法 $p^j$ で高々一剰余類なので、
各点の合計は $m_{p,y}+T/(p-1)$ 以下。$m_{p,y}>0$ の点数を素数ごとに $c_p$ とすると
$$
 \sum_{p>n}\frac{c_p\log p}{p-1}
 \ll n\sum_{p\le n^2}\frac{\log p}{p}+\frac{\log\mathcal D}{n^2}
 \ll n\log n .
$$
以上が (3)。さらに各該当点で $r$ が最大になる $t$ 一つを取り除くと、
切断なしでも各 $j$ の個数は $T/p^j$ 以下。非孤立なら $m_{p,y}>0$ なので、
$\sum c_p\le\log\mathcal D/\log n$ 個以下の除外で (5) の大素数部分が従う。

$p\le n$ については $e=v_p(L)$、$p=q$ では最高次だけが残り寄与しない。
$p\ne q$ なら $A_t\bmod p$ は $X^{p^e}$ の多項式で定数項零、
一次係数非零、次数 $\lfloor n/p^e\rfloor$（変数 $X^{p^e}$ で測る）。
従って候補上層点は $c_p\le n/p^e$ 個。$p\le q$ では $p^e>n/p$ より $c_p<p$、
$p>q$ では $\sum_{q<p\le n}1/p=O(1)$ で、合計 $O(n)$ 点。
各点で最大の $t$ を除くと $j>e$ の個数は $T/p^{j-e}$ 以下、
$j\le e$ は $T$ 以下なので $e\log p\le\log n$ から (4) を得る。
非分岐で幾何点を全て数えた和はちょうどノルム付値である。□

$0<\eta<1$ に対し (1), (3), (4) より
$$
 \#\{t\in I:\log M_0(t)+J(t)<\log R_n(t)-\eta n^2\}
 \ll n/\eta+T\log n/(\eta n).
$$
特に $T=\lfloor n^2/\log n\rfloor$ なら $O(n/\eta)$ 個である。
一方 (5) より
$$
 \#\{t\in I:\log M_0(t)<\log R_n(t)-\eta n^2\}
 \ll n^3/\log n+T\log n/(\eta n).
$$
従って $T\log n/n^3\to\infty$ なら密度 1 で $\log M_0(t)\sim\log R_n(t)$。
[旧 #695](https://github.com/porarrirr/yamamura-conjecture/blob/00b49a29b0fae7bf2fef22c7970aedcbf1cb3a65/research/failures/collision-sign-constant-pencil.md)
のように衝突する素数の集合を固定した後、各点の最大深さの例外を分離した。
$q$ を動かしたときの $t=1$ について密度をいうものではない。

## 3. 第一帯域の係数と親への条件を保つ反例族

以下は **補助推論に対する** 反例である。
$\mathcal P=\{p:\exists a\ge1,\ n/2<p^a\le n\}$ と置く。
十分大きい任意の奇素数 $q$ で、上層で同じ値を持つ二つの整数多項式
$B_D,B_T$ が存在し、どちらについても次が成り立つ。

1. 次数 $n$、定数項 $L$、最高次係数 $L/n$、$\log\|B_\bullet\|_\infty\sim n$、
   全ての $p\in\mathcal P$ で $B_\bullet\equiv A\bmod p$ が**係数ごと**に成り立つ。
   $2,q$ を含む。
2. $p>n$ で上層に消滅があるなら $p>\exp(n^{1/4})$ で完全分解し、
   ちょうど二つの上層点だけが等しい深さで消える。親は異なり、逆元同士でもない。
   下層に消滅なし。従って両代表とも $M_0=1$, $J=0$, $\log U\sim n^2$。
3. $B_D'$ は $\Phi_q$ で割り切れる。$B_T$ は全ての原始 $q$ 乗根で
   [#884 の厳密な移送](https://github.com/porarrirr/yamamura-conjecture/blob/cdcd702d8e41b596b0706cfb6e580684c01df1af/research/strategies/harmonic-offset-transport.md)
   を満たす。両代表とも上記の二点では微分は単元にできる。

[以前の二点模型](../failures/fully-split-square-model.md) は第一帯域のスカラーを省き、
同じ親の二点を用いた。
[原始移送を保つ平方模型](https://github.com/porarrirr/yamamura-conjecture/blob/6adb897e054baf0ca9c5b9d33009103ddcfdecfd/research/failures/primitive-transfer-square-model.md)
は任意精度の局所条件と両層の平方性を扱うが、上層で一つの点だけが偶数深さで消える場合を除かない。
ここでは下層の平方性を要求せず、上層で孤立点が皆無となるようにする。

### 3.1 二つの代表の公式

$O=\mathbb Z[X]/\Phi$ では次数 $<d$ の代表を使う。
$u$ を法 $n$ の原始根、$\tau:X\mapsto X^u$ とし、上層の値を
$$
 H=C b\,\tau b\in O
$$
とする。$C$ は 1 または $n/2$ 以下の $\mathcal P$ 外の素数で、$(L/n)/C$ が法 $q$ で平方となるもの。
存在は §3.2 で示す。$1+u$ は法 $n$ で可逆。
$0\le s<q$ とし
$$
 D_s(H)=\sum_{0\le j<q-1}(s+qj)H_{s+qj},\qquad E_s=q(s+d/2).
$$
両代表を
$$
 B_\bullet=H+\Phi\sum_{s=0}^{q-1}c_s X^s+(L/n)(X^n-1),\qquad c_0=L+L/n-H_0
$$
で定める。$1\le s<q$ ではそれぞれ
$$
 c_s^D=(D_0(H)+E_0 c_0+L-D_s(H))/E_s,\qquad
 c_s^T=c_0+(sH_s-L)/d .                                      \tag{6}
$$
実際 $x^q=1$ で $xB_D'(x)=L+\sum_s(D_s(H)+E_sc_s^D)x^s$、
右辺の $L$ を定数係数に含めると全係数が一致する。
原始 $q$ 乗根 $x$ では
$$
 (q-1)B_T(x)=L+(q-1)H(x)+\sum_{s=1}^{q-1}sH_s x^s .
$$
これは #884 の上層値による移送そのもの。実際 $nH_s=\sum_y(1-y^q)y^{-s}H(y)$ ($s<q$)、
$nH(x)=q\sum_y(1-y^q)H(y)/(1-x/y)$ である（上層全点での直交性と Lagrange 補間）。
本物の $H^*=A\bmod\Phi$ は $H^*_0=L+L/n-L/d$、
$H^*_s=L/s-L/(d+s)$ ($1\le s<q$)。どちらの公式でも $c_s=L/(d+s)$ に戻る。

### 3.2 小さいスカラーの選択

$L/n$ が平方剰余なら $C=1$。そうでなければ $x=\lfloor n/2\rfloor$ 以下で
$\mathcal P$ の素因数を持たない平方非剰余を一つ取れば、その素因数の一つが使える。
以下その存在を確認する。$z=q^{1/(100\log\log q)}$、
$k$ を $20\log\log q$ 以上の最小の奇数とする。
$z$ 以下の素因数を除いた非剰余の個数は
$$
 (1+o(1))\frac{q-1}{2q}x\prod_{\ell\le z,\ \ell\ {\rm prime}}(1-1/\ell)\gg x/\log z .
$$
実際 $m$ が小素数の積なら $m$ の倍数の非剰余は $(q-1)x/(2qm)+O(q)$ 個。
Bonferroni を $k,k+1$ 次で切れば総誤差は $O(q(k+2)z^{k+1})=o(x/\log z)$、
積の打切り誤差は $S^k/k!=o(1/\log z)$、
$S=\sum_{\ell\le z,\ \ell\ {\rm prime}}1/\ell=\log\log z+O(1)$
（Mertens の評価）。同様に非剰余の条件を外すと $x/p$ 以下で小素数を除いた個数は
$\ll x/(p\log z)+(k+2)z^{k+1}$。
$z<p\le x$ の $\mathcal P$ の素数は $p\le q$ かつ
$(n/2)^{1/a}<p\le n^{1/a}$ のいずれかにあり、$2\le a\le\log n/\log z$。
各区間の逆数和は素数の個数の上界から $O(a/\log n)$、合計 $o(1)$。
従ってこれらの倍数をさらに除いても正の個数が残る。

### 3.3 (6) の分母と第一帯域を同時に処理する

$p\ne q$ で $l_p=v_p(\operatorname{lcm}(d,E_1,\ldots,E_{q-1}))$ とする。
$p^{l_p}\le n$ である。実際 $p\ne q$ なら $q-1$ または $d/2+s$ の約数である。
次の局所指定は全て $b$ を上層の単元にする。

* $p=q$ では $b$ をスカラーで $Cb^2\equiv L/n\bmod q^2$ と指定する。
  $H-H^*$ は法 $q$ で零、$q$ の倍数でない添字では法 $q^2$ で零。
  従って $D_s$ の差は全て $q^2$ で割れ、$q^2\mid E_0$、$v_q(E_s)=v_q(d)=1$ ($s>0$)
  なので (6) は整数的で両代表は $A\bmod q$ に戻る。
* $p\notin\mathcal P$, $l_p>0$ では $p\nmid d/2+i$ となる $1\le i<q$ を選び、
  $b=X^{(q+i)/(1+u)}\bmod p^{l_p}$ とする（指数は法 $n$）。
  $H=CX^{q+i}$ となり $H_0,\ldots,H_{q-1}$ および $p\mid E_s$ となる全ての $D_s$ と
  $D_0$ は指定精度で零。$p^{l_p}\mid L/n$ だから (6) は整数的。
* $p\in\mathcal P$, $p\ne q$ では $P=p^a\in(n/2,n]$。
  法 $p$ で $H=H^*=(L/P)X^P$ とする。$X^{P/(1+u)}$ に掛ける単元は
  $(O/pO)^{\tau^2}$ から取れる。代数閉包上で $\tau$ は $d$ 点の一巡置換だから、
  この部分環は二次エタールで $\tau$ が交換する。従って $b_0\tau b_0=(L/P)/C$
  は分裂環または二次有限体のノルムの全射性によって解ける。$p=2$ でもよい。

最後の場合に $l_p>0$ なら、次の線形形式の値を $H^*$ と法 $p^{l_p+1}$ で合わせる。
$$
 H_s\ (1\le s<q),\qquad
 \Gamma_s=D_0(H)-E_0H_0-D_s(H)\ (1\le s<q,\ p\mid E_s).
$$
これで (6) の除算後も法 $p$ の一致が残る。以下、この持ち上げで生じる余次元一の問題を解く。

$b\mapsto b(1+p^j Z)$ ($j\ge1$) の次の桁の変化は $(L/P)X^P(1+\tau)Z\bmod p$。
像の余次元は一巡置換から 1。像を零にする非零線形形式 $f$ は
$$
 f(X^k)=
 \begin{cases}
 0&k\not\equiv P\bmod q,\\
 \left(\frac{(k-P)/q}{q}\right)&k\equiv P\bmod q
 \end{cases}
$$
と取れる。括弧は Legendre 記号を法 $p$ に落とす。
各剰余類の $q$ 個の値の総和が零で、$f(X^{P+uj})=-f(X^{P+j})$ なのでよい。

全空間上で上の形式は独立である。実際各 $s$ ごとに $X^{s+qj}$ ($1\le j\le q-2$)
のどれかで $\Gamma_s$ の係数が非零で、他の行は零。
さらに $i=P\bmod q\in[1,q-1]$ とし、$X^{i+qj}$ ($1\le j\le q-2$) 上で見ると、
$f$ は高々一か所を除いて非零。$\Gamma_i$ がなければ直ちに行空間の外にある。
あれば $j_0=(q-1)/2$ でその係数 $-(i+qj_0)$ は零。
$P=i+qj_0$ である場合だけが残る。この場合 $j=j_0+1,j_0+2$ での
係数比は $1:2$、$f$ は $1:\pm1$。$p\ge5$ で一致しない。
$p=2,3$ なら $j=j_0+p$ で $\Gamma_i$ だけが零になる。十分大きい $q$ で全て範囲内である。
従って像に制限しても全行独立で、一桁ずつ指定できる。□

### 3.4 上層の全素因数を同時に制御する

§3.3 の法に未指定の $p\le n^{2/3}$ と $C$ の素因数で $b=1\bmod p$ を加え、
各素数で最大の指定精度を取った法の積を $M$ とする。
$\log M=n/2+o(n)$ である。素数定理で $n/2<p<n$ が主項を与え、
他は $O(n^{2/3}\log n+q\log n)$ 以内（分母の追加は $d\prod_{s>0}E_s$ で評価）。
$F$ を係数が $[0,M)$ の CRT 代表とし、
$$
 Y=\exp(n^{1/4}),\quad Z=\lfloor\exp(n^{3/4})\rfloor,\qquad
 b=F+M(w+\sum_{i=1}^{d-1}v_i X^i)
$$
で $w\in[3nZ,4nZ)$、$v_i\in[0,Z)$ の整数を独立一様に選ぶ。
全複素上層点で $|b|\asymp nMZ$、従って $\log |N(b)|\sim n^2/2$。
巡回積の後、$X^{d+s}$ を $-\sum_{0\le j<q-1} X^{qj+s}$ に置き換える操作と
(6) は多項式倍までしか高さを増やさない。両端と合わせて高さの主張を得る。

ここからのふるいは[以前の証明 §§2–3](../failures/fully-split-square-model.md)の拡張である。
$p\le Y$, $p\nmid M$ で $b$ が上層のどこかで消える事象を考える。
$v_i$ ($i\ge3$) を固定すると法 $p$ の三変数で確率は
$\rho_p\le(d/f)p^{-\min(f,3)}$, $f=\operatorname{ord}_n(p)$。
これは一軌道に一条件、評価行 $1,y,y^2$ の階数が $\min(f,3)$ だからである。
$f=1,2$ のときそれぞれ $p=2kn+1,2kn-1$ であり、他は $p>n^{2/3}$ なので
$\max\rho_p\le1/2$, $\sum\rho_p\le(\log Y)/2+O(1)$, $\sum\rho_p^2=O(1)$。
従って独立積は $\gg Y^{-1/2}$。
$10\log Y$ 以上の最小の奇数 $k$ で Bonferroni を切ると、
積の打切り誤差は $(e\sum\rho_p/(k+1))^{k+1}$ 以下、
箱と CRT の総誤差は $3(k+1)Y^{2k}/Z$ 以下（各座標の誤差は法を長さで割った値以下）。
どちらも $o(Y^{-1/2})$。従って $b$ の上層ノルムが $Y$ 以下の素因数を持たない割合は
$\gg Y^{-1/2}$ である。

$p>Y$ では、上層点 $y$ ごとに $b(y)=0$ を $w$ について解き、
以下に代入した積を考える。

* 他の上層点 $z$ の $b(z)$。
* 全下層点 $x$ での $B_D(x),B_T(x)$。
* $z=y,y^{u^{-1}}$ での $B_D'(z),B_T'(z)$。

分母は $Mw$ の形で $w$ が入るため (6) の分母を払えばよく、
その素因数は $n$ 以下。全 $y$ で積を取れば Galois 不変で、分母を払った積は
$v_i$ の整数係数多項式、全次数 $O(n^2)$ となる。
これは零多項式でない。第一種は $v_1$ の係数が $M(z-y)\ne0$。
残りは有理数で $v_i=-F_i/M$ とすれば代入後 $b$ が恒等的に零、$H=0$。
このとき $B_T(x)=L/(q-1)\ne0$、$B_D(x)=q\sum_s c_s^D x^s\ne0$
（$s>0$ の係数が全て同じにならない）。
どちらの代表も $\Phi$ で割れ、非零かつ次数 $n<2d$ なので
既約性から上層のどの点でも微分は非零である。

よって箱で積が零の割合は $O(n^2/Z)$（一変数の根の個数からの帰納法）。
非零なら積の絶対値の対数は $O(n^3)$ で、問題の同時消滅を許す素数は $O(n^3)$ 個以下。
各素数と $y$ に対し $w\bmod p$ は高々一通りなので、さらに失う割合は
$O(n^4(1/Y+1/Z))=o(Y^{-1/2})$。ふるいを通る $b$ が存在する。

以上により $p\mid N(b)$ では上層の一つの幾何点 $y$ だけで $b$ が消える。
従って完全分解し、$H$ は $y,y^{u^{-1}}$ で等深さを持つ。
$u\not\equiv\pm1\bmod q$ より親は異なり逆向きでもない。
下層の同時消滅はなく、$C$ の素因数は $n$ 以下だから $U=|N(b)|^2$ である。□

## 4. 残る問題と検算

(3) は異なる定数項で共有される差の積による上界を与えるが、定数項 1 に
$O(n^2)$ が集中する可能性を排除しない。§3 の二点模型は (2) の $V$ の項だけで
全質量を負担する。従って下層と結びつけるだけでは、二つの代表の各条件の範囲で
$V$ の小ささは出ない。一方、上層の全停留条件を同じ次数で課すとこの模型は外れる。
当面の十分条件は実際の $A$ について、(2a) の $2V'+J'$ を
$(c-\delta)n^2/B$ 以下にすること（固定 $\delta>0$）。これが必要条件とは主張しない。

[専用スクリプト](../../Yamamura/Research/check_harmonic_isolated_contact.py) は
同じディレクトリの `check_harmonic_repeated_depth.py` の整数演算を利用する。
Python 3.14.5、標準ライブラリ、次で再現できる。

```sh
python3 -B Yamamura/Research/check_harmonic_isolated_contact.py
```

* $(q,p)=(5,101),(7,197),(11,727),(13,677)$ で実際の $h$ に対して
  $0\le t<p$ を全て調べ、さらに衝突の各上層点の深さを 5 に指定した $t$ も調べる。
  $p^8$ まで計算し、使った深さは全て 8 未満。
  (3) の証明の点ごとの切断を合計した値と $\sum a_i-g_p$ の一致を確認した。
  前者の $0\le t<p$ での総和は順に $4,11,21,27$。
  いずれも上層だけの衝突と下層を伴う衝突の双方があり、$g_p>0$ でも孤立しない場合を含む。
* $5\le q\le31$ の全 9 素数で §3.3 の CRT と各桁の線形方程式を実際に解き、
  (6) の整除、両端、第一帯域の全係数、下層の微分または移送を整数演算で確認した。
  $q=5,7$ ではさらに $R=|N(b)|$（それぞれ 855, 3085 ビット）が $L$ と互いに素で、
  法 $R$ で $\Phi,b$ の Euclid 除法が単元ピボットで一次 gcd に終わることを確認。
  従って $R$ の各素因数で $b$ に上層の根は一つだけであり、$H$ にはちょうど二つ。
  両代表で親の区別、下層ノルムとの互いに素性、二点での微分の単元性も検査した。
  この小実験は固定乱数種の小箱を使い、漸近的な高さや $Y$ の評価は紙上の証明に依る。
  Lean による形式化は行っていない。
