# 二層の全衝突を補正する符号と、向きを変えた一次式の検出率

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)（探索段階、
`odd-prime-witness`）。**総付値が偶数の素数の寄与を、個々の素点の符号ごとに消す**。
この補正後、非平方なら、向きを等確率に選んだ一次式で許容標本の少なくとも
$1/6$ が負となる。定数項を $1$ に固定するなら二次式でも検出できる。
いずれも非平方と同値な判定であり、各残余根での非平方性の証明ではない。

[固定素数の内部対除去](fixed-prime-pair-removal.md)は部分体に下ろして対を除き、
[同時消滅](simultaneous-norm-contact.md)は二根の深さと単元を調べる。
ここでは各層の全ての素点を残し、重なりの最小深さでなく**深さの積の偶奇**を使う。
[#805](https://github.com/porarrirr/yamamura-conjecture/pull/805) の相互法則型符号や
[#899](https://github.com/porarrirr/yamamura-conjecture/pull/899) の短いマスクと異なり、
ここで判定するのは根ごとの符号を全ての重なりで補正した積である。

## 1. 対象と符号

$q\ge5$ は素数、$n=q^2$、$L=\operatorname{lcm}(1,\ldots,n)$、
$A(X)=L(1+\sum_{j=1}^n X^j/j)$ とする。$d=q,n$ について
$\zeta_q=\zeta_n^q$、$K_d=\mathbb Q(\zeta_d)$、
$\mathcal O_d=\mathbb Z[\zeta_d]$、$G_d=\operatorname{Gal}(K_d/\mathbb Q)$、
$A_d=A(\zeta_d)$、$I_d=(A_d)$ と置く。絶対ノルムを $N$ とする。
$2$ および $q$ で $A$ の還元はそれぞれ最高の $2$ 冪、$q^2$ を指数とする
一つの単項式だけになるため、両層ともこれらの素数の上で単元である。
特に $A_d\ne0$ で、複素共役を対にして
$$
 W=NI_q\,NI_n=\prod_{d=q,n}\operatorname{Res}(\Phi_d,A)>0,\qquad
 \operatorname{disc}(A/L)=(q/L^{(n-1)/2})^2W.
$$
最後は [全導手積の式](../../Yamamura/Research/TruncatedLogConductorProduct.lean)。
従って $W$ 非平方から [奇平方の帰着](../../Yamamura/Research/OddSquareGalois.lean) が使える。
以下の判定自体には二進四分位や残余集合の仮定は不要である。

$p\mid W$ ごとに、二層の $p$ 上の全素点の直和集合を添字 $i=(d,\mathfrak p)$ で表す。
いずれも不分岐で、$f_i=\operatorname{ord}_d(p)$ は剰余次数、
$v_i=v_{\mathfrak p}I_d$、$x_i=\zeta_d\bmod\mathfrak p$ の位数は $d$、
$\chi_i$ は剰余体の二次指標とする。
異なる $i$ は幾何学的には互いに素な Frobenius 軌道に対応し、
正の深さのものを接触と呼ぶ。重要なのは
$$
 s_p=v_p(W)=\sum_{i\mid p} f_i v_i
$$
であって、素点数や下層・上層それぞれの付値ではない。

奇ノルムの整イデアル $J$ とその各素因子で単元な $U$ に
$[U;J]=\prod_{\mathfrak p}\chi_{\mathfrak p}(U)^{v_{\mathfrak p}J}$ と定める。
これは $\mathcal O/J$ での $U$ 倍の置換の符号なので、定義に現れる素因数分解は計算に
必須ではない。実際、安定部分群と商の位数が奇数なら置換の符号は両者の符号の積：
各ファイバーの平行移動は奇位数ゆえ偶置換である。組成列を取り、剰余体上では
乗法群の生成元が非零元に偶数長の一巡回を与えることを使えばよい。

マスクを次のいずれかとする：
$$
 P(X)=1+tX,\quad t+X,\quad 1+uX+vX^2,\qquad
 4q\mid t,u,v .
$$
$U_d=P(\zeta_d)$ とし、各層で $(U_d)+I_d=\mathcal O_d$ のとき許容と呼ぶ。
有理ノルムが互いに素という強い仮定ではない。これらは零でなく、
$2,q$ 上で単元である。許容なら
$$
 [U_d;I_d]=[A_d;(U_d)]. \tag{1}
$$
実際、二次 Hilbert 記号の積公式を $K_d$ で $A_d,U_d$ に適用する
（[Milne, Class Field Theory, VIII 5.7–5.10](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=256)）。
無限素点は複素。奇素点では両方が単元なら $+1$（分岐素数 $q$ もこれに含む）、
片方のみが非単元なら他方の二次指標をその付値乗したものになる。二進素点では
$U_d$ は $1$ または $\zeta_d$ に法 $4$ で合同。後者なら奇位数ゆえ平方な
$\zeta_d$ で割る。$u'=1+4a$ の平方根を添加する拡大は
$Y^2-Y-a$ の還元が分離的なので分裂または不分岐であり、単元 $A_d$ はノルム。
これで全ての場所を数えた。

## 2. 素因数分解を使わない重なりと投影

同じ整数環の非零整イデアル $I,J$ に対し $D=I+J$ とし、
$$
 \mathcal H(I,J)=
 \begin{cases}
 \mathcal O & (D=\mathcal O),\\
 D/\mathcal H(D,IJ/D^2)&(D\ne\mathcal O)
 \end{cases}
$$
と定める。$D$ は両方を割るので $IJ/D^2$ は整で、再帰先のノルムの積は
$NI\,NJ/ND<NI\,NJ$。帰納法で再帰先の値はその第一引数 $D$ を割り、
商は整で $D$ を割る。この停止証明は一方が単位イデアルの場合も含む。

一つの素点での入力の深さが $x,y$、$a=\min(x,y)$ なら出力の深さは
$$
 h(x,y)=
 \begin{cases}
 0 &(a=0),\\
 a-h(a,|x-y|)&(a>0)
 \end{cases}
 \qquad\text{で}\qquad h(x,y)\equiv xy\pmod2. \tag{2}
$$
$a=0$ の場所は他の場所で再帰が続いても深さゼロである。
$a>0$ なら和が $a$ 減るので、$0\le h\le a$ および
$xy=a(a+|x-y|)\equiv a-a|x-y|$ から従う。
例えば $h(1,2)=0$ で、普通の gcd の最小深さとは異なる。

次の符号を定義する。最後の積は $K_q\subset K_n$ で上層へ移す。
$$
\begin{aligned}
 Z(P)={}&
 \prod_{d=q,n}\left(
  [A_d;(U_d)]\prod_{\sigma\in G_d,\ \sigma\ne1}
        [U_d;\mathcal H(I_d,\sigma I_d)]\right)\\
 &\ \cdot\prod_{\tau\in G_q}
   [U_n\,\tau(U_q);\mathcal H(I_n,(\tau I_q)\mathcal O_n)] .
\end{aligned} \tag{3}
$$
いずれの入力もその分母イデアルの各素因子で単元である。後二種類の積には
**実際の** $I_q,I_n$ が必要であり、二次指標の表だけでは決まらない。

**投影公式。**
$$
 \boxed{\displaystyle Z(P)=
 \prod_{\substack{p\mid W\\s_p\ {\rm odd}}}\ \prod_{i\mid p}\chi_i(P(x_i))^{v_i}.} \tag{4}
$$

(1) で第一因子を戻して、一つの $p$ 上で $\chi_i(P(x_i))$ の指数を調べる。
同じ層の $j$ を $i$ に送る元は分解群の大きさ $f_j$ 個で、
$j=i$ なら恒等元を除くので $f_i-1$ 個。異なる層では、上層の素点
$\mathfrak P$ と下層の $\mathfrak Q$ を固定し、
$\tau\mathfrak Q=\mathfrak P\cap\mathcal O_q$ とする $\tau$ は $f_q$ 個
（ここだけ $f_q,f_n$ は各層の剰余次数）。不分岐なので延長した深さは不変。
上層側の指数には $f_q$ 倍、下層側は剰余体の拡大次数 $f_n/f_q$ により
$\chi_{\mathfrak P}(\tau U_q)=\chi_{\mathfrak Q}(U_q)^{f_n/f_q}$
なので合計 $f_n$ 倍の寄与になる。従って指数は
$$
 v_i+(f_i-1)h(v_i,v_i)+\sum_{j\ne i} f_j h(v_i,v_j)
 \equiv v_i s_p\pmod2
$$
となり (4) が従う。二つの奇深さが同じ層にあっても別の層にあっても、
また差が $2\bmod4$ であっても、総付値が偶ならその素数の寄与は全部消える。
別の言い方をすると、(4) は $\prod_d[U_d;\mathcal H(I_d,W\mathcal O_d)]$
にも等しい。(3) の利点は $W$ をまとめて作る代わりに、マスク側の分母と
同一層・異層の各重なりだけに分けられることにある。

## 3. 向きを変えた一次式での完全な検出

**命題。** $W$ が非平方であることと、少なくとも一つの許容な
$1+tX$ または $t+X$ が $Z=-1$ を与えることは同値。

一方向は (4)。逆に $s_p$ が奇数である素数 $p$ を一つ**仮定して**選ぶ。
$\mathbb F_p^\times$ の非平方元 $a$ で $1+a x_i\ne0$ となるものを選べる。
$p\equiv3\bmod4$ なら $a=-1$ でよく、$p\equiv1\bmod4$ なら
$x_i\in\mathbb F_p$ のとき $-1/x_i$ は平方なので任意の非平方元でよい。
$x_i\notin\mathbb F_p$ はそもそも禁止値を与えない。
二つの整数 $t_1,t_2$ を **別々に** CRT で
$$
 t_1\equiv a,\quad t_2\equiv a^{-1}\pmod p,\qquad
 t_1\equiv t_2\equiv0\pmod{4q\prod_{\ell\mid W,\ \ell\ne p}\ell}
$$
と取る（積は異なる素数上）。他の素数では $P_1=1+t_1X$ と $P_2=t_2+X$ は
それぞれ $1,X$ で、奇位数の $x_i$ は自身の剰余体内で平方。選んだ素数では
$$
 (1+a x_i)(a^{-1}+x_i)=(1+a x_i)^2/a,
 \qquad \chi_i(a)=(-1)^{f_i}.
$$
従って $Z(P_1)Z(P_2)=(-1)^{s_p}=-1$。同じ数を両方の係数にする主張ではない。
この CRT 構成は存在を示したい素数を入力にするので、それ自体は選択原理ではない。

### 位置を知らずに測る検出率

$W$ が非平方のとき、向きを等確率、$j$ を $0\le j<W$ から独立一様に選んで
$t=4qj$ とすれば
$$
 \Pr(Z=-1\mid\text{許容})\ \ge\ 1/6. \tag{5}
$$
ここでは $W$ を周期に使うだけで、未知の奇付値素数の位置も分解も
標本を選ぶためには要らない。証明には対を作るが実際の標本は一つでよい。

まず $p\mid W$ での有理接触根（$v_i>0,\ f_i=1$）の数を $r$ とすると
$$
 4r\le p-3. \tag{6}
$$
$r=0$ なら明らか。$r>0$ なら $p\equiv1\bmod q$ なので $p\ge2q+1$。

* $p\le n$ なら $p^2>n$ で $b=\lfloor n/p\rfloor\le(q-1)/2$。
  $A$ の還元は $X^p\sum_{h=1}^{b}(X^p)^{h-1}/h$ の非零定数倍なので $r\le b-1$。
* $n<p<2n+1$ なら上層の有理根はなく $r\le q-1$。$q\ge5$ から (6)。
* $p\ge2n+1$ なら $A'=L(1+X+\cdots+X^{n-1})$ も全ての接触根で
  消えるので各根は少なくとも二重、$r\le(n-1)/2$。

$4q$ は $W$ と互いに素なので、各 $p\mid W$ において $t\bmod p$ は独立一様。
第一の向きの禁止値は $-x_i^{-1}$、第二は $-x_i$ で、ともにちょうど $r$ 個。
許容で条件付けても向きは公平で各素数の選択は独立である。
第一の向きの許容剰余を第二へ非零なら逆数、零なら零で結合する。
両側とも正しい一様分布で、零では前述の $1,X$ が寄与 $+1$ を与える。

$s_p$ が奇数の素数を一つ固定し、他の全座標を固定する。
非零剰余 $a$ における二つの符号の積は、他座標から来る定符号に
$(a/p)$ を掛けたもの。従って、積が負になる剰余は少なくとも
$(p-1)/2-r\ge(p-r)/3$ 個。これらの対では少なくとも一方が負なので (5) を得る。

採択率にも高さ依存の下界がある。$J=\max(1,\lceil\log_2 W\rceil)$ とする。
$r>0$ の素数を、上層の有理接触がなければ $p=2qk+1$、
あれば $p=2q^2k+1$ の二組に分ける。同じ組の $k$ は相異なり、
前者では $r\le q-1$、後者では $r\le q^2-1$ なのでともに $r/p\le1/(2k)$。
各組高々 $J$ 個だから
$$
 \Pr(\text{許容})=\prod_{p\mid W}(1-r_p/p)
 \ge\prod_{k=1}^J(1-1/(2k))^2\ge 1/(4J).
$$
最後は $k=1$ の因子が $1/4$、$k\ge2$ では $1-1/k$ 以上であることから従う。
これは定数の採択率や小さい係数の保証ではない。$W$ を求められる場合は
そもそも整数平方根でも判定できる。(5) の意味は**衝突を補正した後の
負符号が、非平方ならば全周期で例外的にまれにはなり得ない**ということである。

## 4. 定数項 $1$ の二次式だけでも十分

$s_p$ が奇数と仮定する。$\mathcal C$ を深さが正の全ての幾何学的根、
$\mathcal D$ をそのうち深さが奇数の根とする。各素点につき Frobenius 軌道
全体を一度入れる。$p>n$ なら $|\mathcal C|\le n-1\le p-2$。
$p\le n$ なら $p^a$ を $n$ 以下最大の $p$ 冪、$b=\lfloor n/p^a\rfloor<p$
として $A$ の還元は $X^{p^a}\sum_{h=1}^{b}(X^{p^a})^{h-1}/h$ の
非零定数倍。Frobenius の全単射性から $|\mathcal C|\le b-1\le p-2$。
$$
 D(T)=\prod_{x\in\mathcal D}(1+Tx)\in\mathbb F_p[T],\qquad
 m=\deg D=|\mathcal D|\equiv s_p\bmod2
$$
は相異なる非零根から作る非定数多項式で、平方因子をもたない。
$\mathbb F_{p^2}$ 上で二次指標和の
[Weil 評価（定理 3.7）](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14)
を使える。必要なのは代数閉包でも平方でないことで、
$D$ の根が $\mathbb F_{p^2}$ 内にあるという仮定は不要である。
負となる $a$ の個数 $z$ は
$$
 2z\ge p^2-m-(m-1)p\ge 2(p+1).
$$
$\mathbb F_p$ 上の非零値は拡大体で平方だからこれらの $a$ はすべて
$\mathbb F_p$ の外にある。$1+a x=0$ を与える $x\in\mathcal C$
の禁止値は高々 $p-2$ 個。$1+a^p x=0$ を加えても $\mathcal C$ が
Frobenius 不変なので禁止集合は変わらない。従って負で禁止されない
$a$ を選べる。

$p$ で $P=(1+aX)(1+a^pX)$ とすれば、各剰余体での二次指標を
$\mathbb F_p$ へのノルムで降ろして
$$
 \prod_{i\mid p}\chi_i(P(x_i))^{v_i}
 =\left(\frac{\prod_{x\in\mathcal D}P(x)}p\right)
 =\left(\frac{D(a)D(a)^p}p\right)=\chi_{\mathbb F_{p^2}}(D(a))=-1.
$$
一次係数 $u$ と二次係数 $v$ をそれぞれ法 $p$ で $a+a^p,aa^p$ に、
法 $4q$ と他の全ての $\ell\mid W$ で零に CRT で持ち上げる。
この許容マスクは他の場所で $1$ となるから $Z=-1$。
逆は (4)。この構成も $s_p$ が奇数の素数を前提とする。

## 5. 分母側の計算と独立照合

(1) の右辺は低次式のとき整数の Jacobi 記号で求められる。
分母 $1$ の記号は $+1$ とする。一次式の両方向とも
$B=\Phi_d(-t)>0$ とすると、$\mathcal O_d/(U_d)$ は
$\mathbb Z/B$ で、$\zeta_d$ は第一の向きで $-t^{-1}$、第二で $-t$ に移る。
$\Phi_d$ の相反性と $\gcd(t,B)=1$ による。ここで $A$ を評価し、
分母 $B$ の Jacobi 記号を取る。

二次式は $Y=\zeta_d^{-1}$、$Q=Y^2+uY+v$ とし、$Q$ で割った余りを
$\Phi_d\equiv aY+b$、$A(Y^{d-1})\equiv mY+r$ と書く。
後者は $\Phi_d=0$ の下で $Y^d=1$ を使い、先に指数を法 $d$ で畳んでもよい。
$g=\gcd(a,b)>0$、$c=a/g$、$e=b/g$、$B=e^2-uce+vc^2$ とすると
$$
 [A_d;(U_d)]=
 \left(\frac{r^2-umr+vm^2}{g}\right)
 \left(\frac{r-emc^{-1}}{B}\right). \tag{7}
$$
実際、$T=\mathbb Z[Y]/Q$ で商環は $T/g(cY+e)$、位数 $g^2B=N(U_d)$ は
正の奇数である。$T/g$ への写像の核は $T/(cY+e)$ に同型で
$\gcd(c,B)=1$ より $Y=-e/c$ の $\mathbb Z/B$ と同型。
$T/g$ は加法群として $(\mathbb Z/g)^2$ で、$mY+r$ 倍の行列式は
$r^2-umr+vm^2$。各素数冪の濾過で $\mathbb F_\ell^2$ に帰着すると、
基本変形のうち剪断は奇位数、対角行列では行列式の二次指標が置換の符号
なので (7) を得る。非許容なら同じ二式の右辺は零となる。

### 実係数の検算

[検算スクリプト](../../Yamamura/Research/check_prime_rational_polarization.py)：
Python 3.12.16、python-flint 0.9.0。リポジトリ直下で

~~~sh
python3 Yamamura/Research/check_prime_rational_polarization.py
~~~

$q=5,7,11,13$ の各 $d=q,q^2$ で、$N_d=\operatorname{Res}(\Phi_d,A)$
を整数で求め、両層のノルムの gcd が $1$ であることを確認した。
$q=d=5$ だけは $31$ 上に根 $2,4$ があり $v_{31}N_5=2$ なので両深さは $1$。
この場合 $M_d=N_d/31^2$、他は $M_d=N_d$ とする。
$\mathbb Q[X]/\Phi_d$ 上の $A$ の逆元から整数 $z$ の候補を取り、
$\Phi_d(z)=A(z)=0\bmod M_d$ を直接照合する。
この全射 $\mathcal O_d/I_d\to\mathbb Z/M_d$ は例外以外は位数で同型、
例外も二つの $\mathbb F_{31}$ への評価を追加すれば CRT と位数で同型になる。
従ってこれ以外の有理素数上では正の深さの素点は高々一つで剰余次数 $1$。
分母側と独立な評価 $\left(\frac{P(z)}{M_d}\right)$ に
例外の場合だけ $\left(\frac{P(2)P(4)}{31}\right)$ を掛け、
各層で (1) と (7) を零の場合も含めて照合した。
補正後の値は両層の $\left(\frac{P(z)}{M_d}\right)$ の積とも照合した。

一次は各向き $t=4qi,\ 1\le i\le8$、二次は $u=4qi,v=4qj,\ 1\le i,j\le4$。
負の個数は許容なものだけを数える。

| $q$ | 許容 / 全数 | $1+tX$ 負 | $t+X$ 負 | 二次 負 |
|---:|---:|---:|---:|---:|
| 5 | 26 / 32 | 2 | 5 | 4 |
| 7 | 32 / 32 | 4 | 4 | 7 |
| 11 | 32 / 32 | 3 | 3 | 4 |
| 13 | 32 / 32 | 4 | 4 | 10 |

特に $q=5$、$P=1+20X+20X^2$ で両層の (1) はそれぞれ $+1$。
しかし $\left(\frac{121\cdot401}{31}\right)=-1$ なので $Z=-1$。
すなわち $31$ 以外の奇総付値素数が存在する。
これは二進第三区間だが下限未満であり、残余根の証明ではない。
別途 $0\le x,y\le100$ の (2)、$f_i=1,2,3$、$0\le v_i\le4$ の
全三行組、$\mathbb F_5$ の既約三次式 $1+T+T^3$ に対する
$\mathbb F_{25}$ 上の負値 $12$ 個を検算した。三次式は人工例である。

### 証明範囲と次の課題

[Lean モジュール](../../Yamamura/Research/PrimeRationalPolarization.lean) では
`overlap_bit`、`corrected_bit`、`score_bit` が深さの有限和の箇所、
`reciprocal_pair`、`reciprocal_sign`、`reciprocal_odd` が二方向の局所恒等式、
`reciprocal_count`、`paired_count`、`enough_negative` が個数の算術を扱う。
`symmetric_of_odd_score` は実際の導手積への付値同定と補正スコアの奇性を
**仮定して** 固定の多項式の対称群へつなぐ。イデアルの同定、相互法則、
指標和評価、確率の議論は紙上の証明であり、Lean 化したとの主張ではない。

初めの未解決点は、各残余素数根について **$W$ の非平方性を前提とせずに**
(3) で第一の積と重なりの補正が異符号となる入力を作ることである。
(5) によって仮に全周期での負率の正の下界を独立に証明できればよいが、
既存の奇総付値素数に条件付けた議論をここへ逆用はできない。
