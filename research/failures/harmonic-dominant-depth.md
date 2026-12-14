# 非孤立素数での一点の突出と、調和係数を近似する障害模型

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) の `odd-prime-witness` に関する紙上の研究。
[前稿の (2a)](../strategies/harmonic-isolated-contact.md) の $J'$ に限る。
**実際の定数項 1 で $J'=o(n^2/B)$ は未証明**。§1 では実際の多項式で、
突出の総量に応じて根体の整数環に独立な小さい元が多数存在しなければならないことを示す。
特に下層を伴う場合は、下層ノルムだけで指定した素数で分母を許し、根体の整数環との共通部分を取る。
§2 以下は上界を導くための補助推論に対する反例である。

* 上層同士、または上層と下層の一対で、相手の深さを 1 に固定し、
  $J'\ge(1/2-o(1))n^2$ を達成する。次数、両端、第一帯域の全係数を保ち、
  全係数を本物に相対誤差 $o(n^{-C})$（任意の固定 $C$）で近づけてもよい。
  さらに当該二点では高い精度・高い次数まで本物の正次数の微分を保つ。
* 一点を極端に深くしなくても、$p>n^4$ の多数の素数で上層二点だけが深さ $(2,1)$ となり、
  これだけで $J'\ge(1/6-o(1))n^2$ とできる。この版の接触点は非停留にできる。
* 全代表は有理数体上既約で、ガロア群は交代群を含む。
  各版で、下層の停留条件または厳密な原始移送を**別々の代表**に課す。
  全ての上層根での微分を標数零で保つ条件は課していない。指定外の素数での孤立の有無も問わない。

## 1. 固定した $A$ から得る独立な小さい代数的整数

$q$ は奇素数、$n=q^2$, $d=n-q$, $\Phi=\Phi_n$, $G=\Phi_q\Phi$,
$L=\operatorname{lcm}(1,\ldots,n)$, $A=L(1+\sum_{j=1}^n X^j/j)$, $A'=LG$。
$R_e=|\operatorname{Res}(\Phi_e,A)|$、$P(T)=\operatorname{Res}(\Phi,A+T)$。
$p\equiv1\bmod n$ で上層（位数 $n$）の深さを $a_1\ge a_2\ge\cdots$、
下層（位数 $q$）の最大を $b$、$h=\max(a_2,b)$、$g=(a_1-h)_+$ とする。
$B=2^{\omega(q-1)-1}$, $0<\epsilon<1/2$, $Z=n^{3-\epsilon}$, $\lambda=n^{1/2-\epsilon}$ とおく。
$$
 J'(S)=\sum_{p\in S,\ h>0}(g-\lfloor Z/p\rfloor-\lambda b)_+\log p .
$$
$S$ は完全分解素数の集合。全体なら引数を省く。
以下は $Z,\lambda\ge0$ に対して上界として有効であり、模型は前稿の対数付きの選択にも通用する。

$g>0$ なら確かに $v_p(P'(0)/P(0))=-a_1$ である。
唯一の最小付値を使うこの等式は、孤立素数でも同じになる。
[旧 #836](https://github.com/porarrirr/yamamura-conjecture/blob/f113d3bcdac32b4afe7d4e30554255dffcfb0bce/research/strategies/harmonic-positive-moment-minors.md)
の小行列式による深さ復元を用いても、それだけでは総量の制限が出ない。
そこで $A$ の根体を使う。

### 1.1 定数項と次数を固定した分解

$E=\mathbb Q(\theta)$, $A(\theta)=0$ とする。
[OddSquare.irreducible](../../Yamamura/Research/OddSquareGalois.lean) により $[E:\mathbb Q]=n$。
$K=\mathbb Q(\zeta_n)$ とし、$u\in K$ の埋め込み $\zeta_n\mapsto y$ での値を $u_y$ と書く。
$$
 e_y(T)=\frac{A(y)-A(T)}{y-T},\qquad
 \mathcal T(u)=\sum_{y\ {\rm upper}}u_y e_y(\theta)\in E .
$$
この写像は単射で、像 $W$ はトレース零かつ通常のトレース積で非退化である。実際
$$
 \operatorname{Tr}_E e_y(\theta)=A'(y)=0,\qquad
 \operatorname{Tr}_E(e_y(\theta)e_z(\theta))
 =-\mathbf1_{y=z}A(y)A''(y),\qquad A''(y)=\frac{Ln}{y(y-1)}.       \tag{1}
$$
左辺は係数を固定して $\theta$ の共役を走らせる。
$\sum_\theta 1/(y-\theta)=A'(y)/A(y)$ の差または微分で従う。
$A(y)\ne0$ は次数と既約性による。
[旧 #693](https://github.com/porarrirr/yamamura-conjecture/blob/3a4d6dfd143f18127917687a2cfa876857f392be/research/strategies/harmonic-trace-reciprocity.md)
の有理トレース形式の移送に加えて、ここで必要なのは**整数環の中での格子**である。

$\mathcal T(\mathcal O_K)\subset\mathcal O_E$。実際 $A=\sum c_i X^i$ と書くと、
$e_y(\theta)$ の $y^j$ の係数は $\sum_{i>j}c_i\theta^{i-1-j}$。
$\theta$ が局所整なら整であり、そうでないなら $A(\theta)=0$ から
$-\sum_{i\le j}c_i\theta^{i-1-j}$ と書けば整である。

$\Lambda_S=\mathcal O_E\cap\mathcal T(\mathcal O_K[1/S])$ とし、
$\mu_S$ をこの格子の $d$ 番目の逐次極小とする。すなわち全複素埋め込みで絶対値が
$\le\mu_S$ の $\mathbb Q$ 上独立な $d$ 元が初めて取れる値である。
$\mathcal O_K[1/S]$ は $S$ の素数の逆元を添加した環。
さらに緩いテストでは $\Lambda_S$ を $\mathcal O_E\cap W$ に拡大してもよい。

**命題。** 例えば $C_n=2n^3(4n)^4$ として
$$
 \sqrt{L/n}\le\mu_S,\qquad
 \boxed{\ J'(S)\le 2d\log(C_n L/\mu_S)\ }.                    \tag{2}
$$
特に次の二集合を使える。

* 下層を伴う全ての突出には $S_L=\{p\equiv1\bmod n:p\mid R_q\}$。
* 下層に消滅のない非孤立の突出には、上層の臨界値の差の積
  $\mathcal D_n=\big|\prod_{\{y,z\},\,y\ne z}(A(y)-A(z))^2\big|$ を割る完全分解素数 $S_U$。
  これは定数項に依存しない。非零性は[前稿 §2](../strategies/harmonic-isolated-contact.md)。
  $S_U$ を $p\mid\gcd(P(0),P'(0))$ の完全分解素数に絞ってもよい。

片側だけの評価には該当集合を用い、全体には和集合で一度だけ (2) を使える。

**証明。** $\Lambda_S$ の二元のトレース積は $L$ の倍数である。
$p\mid L$ では $u$ の分母は単元であり、(1) で $A''(y)/L=G'(y)$ は整である。
他では根体での整性でよい。独立な $d$ 元の間のトレース積が全て零とはなれないので
$n\mu_S^2\ge L$。

各 $p\in S$ で $h>0,\ g>0$ のときだけ、首位の上層点 $y_p$ に対応する
$K$ の素イデアル $\mathfrak p$ を深さ $k_p=\lfloor a_1/2\rfloor$ で選び、
$I=\prod\mathfrak p^{k_p}$, $m=\mathcal NI$ とする。
$2k_p\ge a_1-1\ge g$ より $2\log m\ge J'(S)$。$(2,1)$ でも $k_p=1$。
ここで
$$
                     \mathcal T(I^{-1})\subset\Lambda_S .       \tag{3}
$$
実際 $p>n$ で $A$ の最高次係数は単元。$\theta$ の任意の局所共役について
$y_p$ と同じ剰余類なら、$A'(y_p)=0$ と $A''(y_p)$ が単元であることから
$v_p(\theta-y_p)=a_1/2$。他なら距離の付値は 0。
従って $e_{y_p}(\theta)=A(y_p)/(y_p-\theta)$ は全共役で付値 $\ge k_p$。
他の $u_y$ は整だから (3) が従う。

$m>1$ なら $I^{-1}/\mathcal O_K$ の $m$ 個の代表をべき基底で単位立方体に取り、
各辺を $m^{1/d}$ 未満の最大の正整数に分割し、同じ小箱に入った二代表の差を取る。
これで非零の $u\in I^{-1}$ で全ての $|u_y|\le2d m^{-1/d}$ が得られる。
$m=1$ では $u=1$ を使う。$\zeta_n^j u$ ($0\le j<d$) は同じ上界を満たし独立。

最後に実際の係数から全ての $|\theta|^n\le(4n)^4$。
$(1-X)A/L=1-\sum_{j=2}^n X^j/(j(j-1))-X^{n+1}/n$ で、
$r=|\theta|\ge1$ のとき $j>\lfloor3n/4\rfloor$ の係数絶対値和は
$1/\lfloor3n/4\rfloor-1/n\le1/(2n)$ ($n=q^2\ge9$)。
ゆえに $r^n/(2n)\le2r^{3n/4}$。
$e_y$ の展開で絶対値は $L(4n)^4\sum_{i=1}^n i/i=nL(4n)^4$ 以下。
従って (3) の $d$ 元の全ての複素絶対値は $C_n Lm^{-1/d}$ 以下である。□

### 1.2 この上界が要求するもの

例えば $S=S_L$ で $\log\mu_S\ge\log L-o(n/B)$ が示せれば混合部分は $o(n^2/B)$。
より一般に $\log\mu_S\ge\log L-\kappa n/B$ ならその部分は
$(2\kappa+o(1))n^2/B$ 以下。これは一つの整数の分母の深さを仮定せず、
根体の実・複素埋め込みでの整数格子の大きさに課した条件である。
ただし無条件の $\sqrt{L/n}$ は主項で $n^2$ までしか与えず、(2a) に必要な水準に届かない。
また $S$ を広く取るほど孤立点や同深さの反復も格子を大きくし得る。

**体判別式を使う別の十分条件。** $D_E=|\operatorname{disc}\mathcal O_E|$、
$[N]_S$ を $S$ に属する素数だけの部分とすると
$$
 J'(S)\le\log[R_n R_q]_S-\log[D_E]_S.                          \tag{3a}
$$
実際 $p\in S$ では $A$ の最高次係数が単元で、
$\mathbb Z_p[\theta]\subset\mathcal O_E\otimes\mathbb Z_p$ の指数の付値の二倍は
$v_p(R_n R_q)-v_p(D_E)$ である。これは $A'=L\Phi\Phi_q$ による判別式公式。
(3) で用いた $e_{y_p}(\theta)/p^{k_p}$ は局所整で、
$\theta^{n-1}$ の係数が $(L/n)/p^{k_p}$ だから商で位数 $p^{k_p}$ を持つ。
従って指数付値の二倍は $2k_p\ge g$ 以上である。

特に $[D_E]_{>n}$ を使って
$$
 J'\le \log(R_nR_q)-\log[D_E]_{>n}.
$$
ここでは $S$ 外の $p>n$ でも指数付値が非負なことを使った。
従って、例えば
$\log[D_E]_{>n}\ge(n-1)\log L-\kappa n^2/B$
なら $J'\le(\kappa+o(1))n^2/B$ である。
実際 $\log(R_nR_q)\le(n-1)\log(L(1+\sum_{j\le n}1/j))$。
この判定は体の分岐に対する独立の下界を要求し、孤立反復まで指数に入るため十分条件は強い。
(2) の下層限定版は体の全判別式の大きさを要求しない。

## 2. 両端と第一帯域を保つ近似の仕組み

[前稿 §3](../strategies/harmonic-isolated-contact.md) の $Cb\,\tau b$ は各対に同じ深さしか与えず
$J'=0$ であった。今回は上層における指定精度を円分環のイデアルの指数に換算する。
以下の $J'$ は作った多項式に対して再定義する。どの構成も十分大きい全ての奇素数 $q$ に適用できる。

### 2.1 代表と許容誤差

$O=\mathbb Z[X]/\Phi=\mathcal O_K$ の元は次数 $<d$ の代表を用い、$H^*=A\bmod\Phi$ とする。
$H\in O$ に対して
$$
 B_\bullet=H+\Phi\sum_{s=0}^{q-1}c_sX^s+(L/n)(X^n-1),\qquad c_0=L+L/n-H_0 .
$$
$D_s=\sum_{j=0}^{q-2}(s+qj)H_{s+qj}$、$E_s=q(s+d/2)$ とし、$1\le s<q$ で
$$
 c_s^D=(D_0+E_0 c_0+L-D_s)/E_s,\qquad
 c_s^T=c_0+(sH_s-L)/d .
$$
両者は $H^*$ で $A$ に戻り、上層の値は $H$、次数 $n$、両端は $L,L/n$。
$B_D'$ は $\Phi_q$ で割れ、$B_T$ は原始 $q$ 乗根 $x$ で
$(q-1)B_T(x)=L+(q-1)H(x)+\sum_{s=1}^{q-1}sH_s x^s$ を満たす。
後者は [#884](https://github.com/porarrirr/yamamura-conjecture/blob/cdcd702d8e41b596b0706cfb6e580684c01df1af/research/strategies/harmonic-offset-transport.md)
の原始移送。詳細は前稿 (6) 参照。特に
$$
 H=H^*+W,\quad X^q\mid W,\quad \deg W<d,\quad \Phi_q\mid W'
 \quad\Longrightarrow\quad B_D=B_T=A+W .                       \tag{4}
$$
この含意は $p>n$ の任意の冪を法としても成立する。
実際 $D_s(W)$ は全て同じで $W_0,\ldots,W_{q-1}=0$。

$\mathcal P=\{\ell\text{ 素数}:\exists a\ge1,\ n/2<\ell^a\le n\}$ とし、
$$
 M=d\prod_{s=1}^{q-1}E_s\cdot\prod_{\ell\in\mathcal P}\ell .
$$
$M$ の素因数は $n$ 以下で、$\log M=n/2+o(n)$ は素数定理から従う。
$H\equiv H^*\bmod M$ なら両代表は整係数で、全ての $\ell\in\mathcal P$ に対して
$B_\bullet\equiv A\bmod\ell$ が係数ごとに成り立つ。さらに
$\|B_\bullet-A\|_\infty\le n^{O(1)}\|H-H^*\|_\infty$。
従って以下の目標は
$$
 \|H-H^*\|_\infty\le L\exp(-n^{3/4}) .                         \tag{5}
$$
このとき両代表の全係数は正で、相対誤差は任意の固定負冪より小さい。
上層・下層ノルムは非零である。実際 $2\in\mathcal P$ で法 2 では単項式に戻る。

**既約性も自動的に残る。** $n/2<\ell<n$ の各素数で、
法 $\ell$ の合同と両端の正確な値により、Newton 多角形の頂点は
$(0,1),(\ell,0),(n,1)$。両辺の傾きの分母はそれぞれ辺の横幅に等しい。
従って局所既約因子の次数は $\ell,n-\ell$ の二つである。
異なる二素数で真因子の可能な次数が交わらず、両代表は $\mathbb Q$ 上既約。
さらに局所次数 $\ell$ はガロア群の位数を割る。
[JordanPrimeCycle の一般定理](../../Yamamura/Research/JordanPrimeCycle.lean)
（gal_alternating_le_of_irreducible_of_long_prime_window）の仮定が成立し、
根への作用は交代群を含む。$q$ での追加精度さえ要らない。

### 2.2 円分イデアルの任意の剰余類の高さ

$O$ の非零整イデアル $I$、指数 $D=[O:I]$ について、係数最大値
$\le 2d D^{1/d}$ の元で $I$ を加法的に生成できる。実際
$0,\ldots,\lfloor D^{1/d}\rfloor$ の係数箱の衝突から非零 $v\in I$ を得る。
$X^jv$ ($0\le j<d$) は独立で、$X^n=1$ の巡回と
$X^{d+s}=-\sum_{i=0}^{q-2}X^{s+iq}$ により係数は $2D^{1/d}$ 以下。
この $d$ 本の基本平行体内で $I$ の剰余代表を取れば生成の主張になる。
同じ操作で任意の $O/I$ の類にこの大きさ以下の代表がある。

互いに素な法の CRT で指定した一つの類に入りながら、さらに $F$ 個の合同を避けたいとする。
各禁止条件がある素数 $p>4F$ 上で $I$ の平行移動に関する非定数のアフィン一次式の零点なら、
各条件ごとにその線形部分が消えない上記の短い生成元を一つ選ぶ。
最初の代表に各生成元の $0,\ldots,4F-1$ 倍を独立一様に加えると、
各条件の確率は高々 $1/(4F)$。従って全部避けられ、係数上界の損失は $1+4F^2$ 倍で済む。
この操作を $H-H^*$ に使う。以下 $F$ は $n$ の多項式以下であり、
$$
 \log D\le d(\log L-2n^{3/4})                                \tag{6}
$$
なら (5) が従う。

### 2.3 使う完全分解素数

$1\le j\le n^2$ に対し法 $n^8$ で $1+n^4+jn$ の剰余類を取る。
全て可逆で異なり、[Linnik の定理](https://www.impan.pl/shop/publication/transaction/download/product/83078#page=1)
により各類から $n^4<p_j\le n^{O(1)}$ が取れる。
特定の指数や GRH は必要ない。以下、上層・下層の根は各 $p_j$ で Teichmüller 持ち上げを使う。
$O$ で一点の値を法 $p^r$ で指定する条件の指数は $p^r$ で、別の点とは独立である。
実際 $O\otimes\mathbb Z_p\simeq\prod_{y\ {\rm upper}}\mathbb Z_p$。

## 3. 深さ 1 の相手を伴う巨大な突出

§2.3 の一つの $p$ と上層 $y$ を取り、相手 $z$ は別の上層点または下層点とする。
上層同士なら同じ親でも異なる親でもよい。$k=\lfloor\sqrt n\rfloor$、
$m=\lfloor n/4\rfloor$ とする。次の指定を法 $p^k$ で実現する。

* $B_\bullet(y)=0$, $B_\bullet(z)=p$。他の全ての非自明な $n$ 乗根では単元。
* $w=y,z$ と $1\le j\le m$ で $B_\bullet^{(j)}(w)=A^{(j)}(w)$。
  特に両方で微分は零、二階微分は単元。

実際 (4) の $W=X^q U$ を作る。上層の指定点では $W$ を
$-A(y)$ または $p-A(z)$ に $(X-w)^{m+1}$ を法として一致させる。
下層のうち相手では同様に $p-A(z)$ に、その他の点 $x$ では
$1-A(x)$ に $(X-x)^2$ を法として一致させる。
各点の差と $X$ は局所単元で、CRT で $U$ を補間できる。
法の次数は多くても $2(m+1)+2(q-1)<d-q$。
従って余った自由度で $U$ に補間法の積のスカラー倍を加えれば、
残る各上層点で禁止スカラーは法 $p$ で高々一つ。$p>n$ なので同時に避けられる。
$W'$ は下層で消える。この操作は両代表に同じ指定を与える。

ここで $H\equiv H^*+W\bmod p^k$ とし、さらに首位の**一点だけ**
$H(y)\equiv p^r\bmod p^{r+1}$ とする。$r\ge k$ で整合する。
$H\equiv H^*\bmod M$ も加えた CRT の指数は
$$
            D=M^d p^{kd+r+1-k}.
$$
(6) を満たす最大の $r$ を取ると
$r\log p=(1/2+o(1))n^2$。実際 $k\log p=O(\sqrt n\log n)=o(n)$。
§2.2 により (5) を満たせる。標数零の両代表で $a_1=r,h=1$、他の点は指定通り。
下層相手なら $b=1$、上層相手なら $b=0$ であり、
$$
 J'(\{p\})=(r-1-\lambda b)\log p=(1/2+o(1))n^2 .
$$
ここで $p>Z$、$\lambda\log p=o(n^2)$ を使った。
$\log U$ にもこの素数だけで少なくとも $(r-1)\log p$ が残る。
上層相手が逆元の場合にも共役消去で $r-1$ が残る。
$V'$ へのこの素数の寄与は高々 $\log p$ である。
なお微分の精度 $k$ は深さ $r$ より小さく、全桁の微分恒等式を主張しない。

## 4. 多数の $(2,1)$ だけで供給する場合

§2.3 の列から
$$
       d\log M+3\sum_{p\in S}\log p\le d(\log L-2n^{3/4})
$$
を満たす最長の先頭部分 $S$ を取る。全 $n^2$ 個では右辺を超え、一つの増分は $O(\log n)$。
従って $\sum_{p\in S}\log p=(1/6+o(1))n^2$。
各 $p$ で異なる上層二点 $y,z$ を選び、
$H(y)=0\bmod p^2$, $H(z)=0\bmod p$ を課す。$M$ の条件も加えた指数は
$D=M^d\prod_{p\in S}p^3$。この類から次を禁止する。

* $H(y)/p^2,H(z)/p$ が法 $p$ で零、または他の上層点で $H$ が消えること。
* 下層点でどちらかの代表が消えること、または $y,z$ でどちらかの代表の微分が消えること。

最初の条件は局所直積により各々非定数。
後者では、局所的な許容変化を法 $p$ で見ると、上層 $y,z$ で消える任意の多項式が使える。
$y$ で法 $p^2$ の条件があるが、上層直積で次の一桁を補えばよい。
そこで (4) の変化を使い、$X^q U$ が下層全点で値 1、微分 0、
$y,z$ で値 0、微分 1 となるよう補間する。次数 $2(q+1)<d-q$ の法で足りる。
これで各条件の非定数性が分かる。禁止数 $F=O(n^3)$、$p>n^4$ より
§2.2 が適用できる。従って (5) と両立して
$$
                  J'(S)=\sum_{p\in S}\log p=(1/6+o(1))n^2 .
$$
上層の二点を非逆元にすればこの集合で $\log U$ に $3\sum_{p\in S}\log p$ が残る。
この構成では $V'$ にも寄与する。二点での微分の単元性はこの版が本物から外れる明示的な理由である。

## 5. 残る課題

[#897 §5](https://github.com/porarrirr/yamamura-conjecture/blob/7976cf259c6cfd41d958361c323be35058cc4b31/research/strategies/fully-split-surplus.md)
の下界と (2a) から孤立を得るには、$c=1/6$（指定された部分族で $1/4$）として
$2V'+J'<(c-\delta)n^2/B$ が十分である。**$J'$ だけでは足りない**。
今回の模型は、下層との関係や第一帯域、アルキメデス的な精度、さらに §3 の局所微分精度を
全部使っても $J'$ を必要な水準に抑えられないことを示す。§1 は本物の全微分恒等式を使う。
まず混合部分だけなら、$S_L$ で $\Lambda_{S_L}$ に全埋め込みが
$L\exp(-\kappa n/B)$ 以下の独立な $d$ 個の元が存在しないことを、
任意の固定 $\kappa>0$ に対して十分大きい $q$ で示すのが一つの十分な未証明命題である。
これは必要条件とはしていない。

## 6. 独立の有限検算

[専用コード](../../Yamamura/Research/check_harmonic_dominant_depth.py)、
Python 3.14.5、標準ライブラリ。隣の `check_harmonic_repeated_depth.py` から
入力多項式と基本演算を読み込む。

```sh
python3 -B Yamamura/Research/check_harmonic_dominant_depth.py
python3 -B -m unittest discover -s tests
```

* $q=3,5,7,11$ で実際の $A$ の Newton 和を有理数で計算した。
  $\mathcal T(\zeta_n^i)$ のべき基底表示のトレース零と、全 $d^2$ 組のトレース積が
  $-{\rm Tr}_K(\zeta_n^{i+j} A(\zeta_n) A''(\zeta_n))$ に一致すること、$L$ による整除を確認。
  組数はそれぞれ 36, 400, 1764, 12100。
* $(q,p)=(7,5765831),(11,214359487),(13,815746439)$ で両代表を整数演算で作った。
  上層同士と上下層の各一対に深さ $(8,1)$、他は零。正次数の微分を法 $p^3$ で
  それぞれ 10, 30, 42 階まで比較した（小さい $q=7$ は補間次数に合わせて短縮）。
  別に上層二点 $(2,1)$ で他は零、両点で微分が単元の代表も確認した。
  全てで両端、第一帯域の全係数、$n/2<\ell<n$ の全素数での Newton 多角形の頂点、
  下層停留または原始移送も検査した。
* 小例では CRT の一代表を取り、(5) の短い代表への置換や多数素数での同時近似は
  実装していない。その存在と (2) の一般性は紙上の証明に依る。
  既存テスト 8 件も成功した。Lean での形式化は行っていない。
