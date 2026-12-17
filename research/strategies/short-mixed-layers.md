# 短い等差数列で奇平方の一次・二次の導手を同時に分離する

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)・
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の数学的証明候補
`short-mixed-layers`。以下の漸近評価は Lean 未形式化。GRH や
Kummer 拡大の分解素数の一様評価は仮定しない。

## 1. 結論

$n=m^2$、$A_n=\operatorname{lcm}(1,\ldots,n)F_n$ とし、同じ $A_n$ に対して
$$
 C_d=\operatorname{Res}(\Phi_d,A_n)\quad(1<d\mid n),\qquad
 V_v=\prod_{1<d\mid v} C_d\quad(v\mid n)
$$
と書く。$V_1=1$。独立性は有理平方類、すなわち各素数での付値の偶奇についていう。
各 $C_d$ は正である。実際、分離性から零にならず、非自明な奇数位数の根は
複素共役対を作る。

**定理。** $\epsilon,\kappa,B>0$ を固定する。ある $\gamma=\gamma(\epsilon,\kappa)>0$
があり、十分大きい $X$ と整数 $H$、
$$
 (\log X)^\epsilon\le H\le X,\qquad
 m_i=m_0+t i\in[X,1.01X]\quad(0\le i<H)
$$
に以下が成立する。$m_i$ は全て奇数、$t$ は正整数で相異なる素因数の個数は
$(\log H)^B$ 以下とする。例外添字は全部合わせて
$O_{\epsilon,\kappa,B}(H^{1/2+\kappa})$ 個以下である。それ以外の各 $m=m_i$ では次が同時に成り立つ。

1. $V_m,V_{m^2}$ は独立。
2. $c\mid m$、$c\le H^\gamma$、$\tau(c^2)\le\gamma\log H$、$q=m/c$ とする。
   $\tau$ は正の約数の個数である。次の $2\tau(c^2)$ 本は $1<d\mid c^2$ の
   $C_d$ が張る空間を法として独立である。
   $$
                    V_{a q},\ V_{a q^2}\qquad(a\mid c^2).
   $$
   $q$ は合成数でもよい。$q$ が素数なら、$V$ を $C$ に替えてもよい。
3. 第2項で $q$ が素数、$c\le(\log X)^{1/5}$ なら、
   **全ての** $C_d$（$1<d\mid m^2$）が独立である。$c$ は任意の奇数でよく、
   第2項の $\tau(c^2)$ の制限を保つ。$c=1$ は素数根に対応する。

いずれも絶対定数 $b_0>0$ に対して素数 $\ell\le b_0\sqrt{\log n}$ の付値を
削除した後にも成立する。第1項は $c=1$ の場合であり、$V_{m^2}$ の非自明性により
[全導手積の定理](../../Yamamura/Research/TruncatedLogConductorProduct.lean) と
[奇平方での同値](../../Yamamura/Research/OddSquareReduction.lean) から
判別式の非平方性と対称群の結論が従う。実際に §4 で $V_{m^2}$ に負の第2帯域符号を与える。

**既存の評価との関係。**
[#959 §9](https://github.com/porarrirr/yamamura-conjecture/blob/2acceb15dd7c8db6a517d9678432f23aba90d2c5/research/strategies/local-signed-concentration.md)
の短い列では、全積だけの例外はさらに少ない。しかし $V_q$ と $V_{q^2}$ の比は
同じ変数の小さい冪の積にはならない。
[#963](https://github.com/porarrirr/yamamura-conjecture/blob/9b547d3db91960dc350cb3d7ad175ad871e02b21/research/strategies/mixed-grid-layers.md)
と [一軸での反射](https://github.com/porarrirr/yamamura-conjecture/issues/870#issuecomment-7792680399)
の $X^{1/2+o(1)}$ は長さ $(\log X)^\epsilon$ の区間には使えない。
ここでは **反射は合成数の法全体に一度、実際の添字を数えるモーメントは各素因数に別々に**
用いる。法の最大素因数が平方根を超える必要がなくなり、短い列でも使える。
最後に小さい導手側を別の帯域素数で調べる。

## 2. 共通に使える素数

$0<\eta<\min(1/100,\kappa/20)$ を固定し、
$$
 K=\log(X^2/(5/2)),\qquad e_0=\left\lceil K/(\eta\log H)\right\rceil,
 \qquad P=\exp(K/e_0),\qquad L=\log P
$$
と置く。$H^{\eta/2}\le P\le H^\eta$、$K\ll P^{2/(\eta\epsilon)}$。
ある固定 $\theta,\delta>0$ に対して、次を満たす相異なる素数を
$\gg P/L^3$ 個選べる。
$$
 \begin{gathered}
 P/2\le p\le2P,\quad p\equiv5\bmod8,\qquad
 2p^e<X^2<(1.01X)^2<3p^e\quad\text{となる整数 }e\ge1,\\
 s=(p-1)/4\text{ は平方自由で全素因数が }P^\theta\text{ 超},\qquad
 D=\gcd(s,\operatorname{ord}_p(2))>P^{1/2+\delta}.
 \end{gathered}\tag{1}
$$
証明を §5 に置く。まずこれを用いて定理を示す。$s$ と $t$ に共通素因数が
ある $p$ は $O(P(\log H)^B/P^\theta)$ 個以下なので捨てる。
$\gamma$ は $H^\gamma<P^\theta$、$H^{4\gamma}\le P^{\delta/2}$
を満たすように十分小さく取る。全ての対象 $c$ に対しても $(s,c)=1$ である。

幾何多項式 $G_v=(Z^v-1)/(Z-1)$ に対し $V_v=\operatorname{Res}(G_v,A_n)$。
(1) では $A_n$ が単元倍の $(Z+Z^2/2)^{p^e}$ に還元される。
$G_v$ はモニックで次数は偶数、$G_v(0)=1$、$G_v(-2)=(1+2^v)/3$ なので
二次指標 $\chi_p$ について
$$
                  \chi_p(V_v)=\chi_p(3(1+2^v)).                     \tag{2}
$$
$p\equiv5\bmod8$ なので 2 は非平方で、位数の 2 部分はちょうど 4。
従って奇数 $v$ で零記号がない。$p\mid n$ も許される。

## 3. 合成数の法での平均

候補 $c$ を固定し、$q$ の法 4 の奇数類も固定する。
$y=q\bmod s$ として、中国剰余定理により
$$
                  2^q=A g^y,\qquad 2^{q^2}=B_1 g^{y^2},
$$
ここで $A,B_1$ の位数は 4、$g$ の位数は $D$ である。
倍率集合 $I,J\subseteq\{a:a\mid c^2\}$ は少なくとも一方が空でないとする。
調べる符号は、$p$ ごとの任意の定数符号を除き
$$
 f_p(y)=F(y)G(y^2),\quad
 F(y)=\chi_p\left(\prod_{a\in I}(1+(Ag^y)^a)\right),\quad
 G(w)=\chi_p\left(\prod_{a\in J}(1+(B_1 g^w)^a)\right).
$$
空積は 1 である。示す評価は
$$
                \left|\mathbb E_{y\bmod s} f_p(y)\right|\le1/2+o(1). \tag{3}
$$
ここで $o(1)$ は全ての $p,c,I,J$ と固定類に一様。

以下、次数 $T$ の多項式が非零の単根を一つでも持てば、その二次指標の
$Y=g^y$ 上の平均は $O(T\sqrt p/D+1/p)$ である。
実際 $Y=Z^{(p-1)/D}$、$Z\in\mathbb F_p^\times$ と引き戻しても
非零単根の逆像は単根であり、
[Weil の指標和評価、定理5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf)
を用いればよい。単根は代数閉包上でよい。

$I\ne\varnothing$ のとき、$y$ と $-y$ を組にし、$G$ の引数が同じことから
$$
  |\mathbb E_y f_p(y)|\le (1+\mathbb E_y F(y)F(-y))/2 .
$$
$1+(AY)^a$ と $1+(A/Y)^{a'}$ が共通根を持てば $A^{2aa'}=1$ になり不可能。
前者の組で $AY$ の位数が $2\max I$ となる点は最大の因子だけの単根である。
分母は偶数乗の単項式を掛けて払える。次数 $O(c^4)$ なので (3) を得る。

$I=\varnothing$ のとき、$w=y^2\bmod s$ の分布は一様分布に対する密度の
二乗平均が高々 $2^{\omega(s)}\le 2^{1/\theta}$である。
実際、平方自由性と中国剰余定理から一つの値の逆像は高々この個数である。
この分布は $w\mapsto4w$ で不変なので $M=\lfloor\sqrt L\rfloor$ として
$$
 |\mathbb E_y G(y^2)|^2\le
 2^{1/\theta}\,\mathbb E_{w\bmod s}
       \left|\frac1M\sum_{j=0}^{M-1}G(4^jw)\right|^2.
$$
$1+(B_1Y^{4^j})^a$ の根の位数の 2 部分はちょうど $4^{j+1}$ である。
実際 $B_1Y^{4^j}$ は位数の 2 部分が 2、$B_1$ は位数 4 である。
異なる $j$ の間で根は交わらず、各組で $B_1Y^{4^j}$ の位数を $2\max J$
とすれば単根になる。従って非対角相関は次数 $O(4^M c^4)$ の評価から $o(1)$、
対角の寄与は $1/M$ となり、こちらの平均は $o(1)$ である。

## 4. 一つの添字で全列を同時に判定する

$s$ の各素因数 $\ell$ にラベル $y_\ell=(m_0+t i)c^{-1}\bmod\ell$
を付ける。これは $c\nmid m_i$ でも定義され、$i\bmod\ell$ の置換になる。
実際に使うときだけ $c\mid m_i$ および $m_i/c$ の法 4 の指定を要求する。
各 $p$ での符号を (3) の関数に任意の定数符号 $\sigma_p$ を掛けたものとする。
固定された一組のデータについて
$$
 \left|\mathbb E_p\sigma_p\big(f_p(m_i/c)-\mathbb E_{y\bmod s} f_p(y)\big)\right|
 \le 1/8                                                        \tag{4}
$$
が $O(H^{1/2}P^{3+o(1)})$ 個を除く全ての $i$ で成立することを示す。
左辺の $m_i/c$ は上の剰余ラベルの意味である。

### 1 個の素因数を動かす

$\ell\in[Z,2Z)$ の相異なる素数 $N$ 個、各 $\mathbb Z/\ell$ 上で
平均零、絶対値 2 以下の実関数 $u_\ell$ を取る。
$r=\lfloor\log H/(2\log(2Z))\rfloor$ とすれば $0<\xi<1$ に対し
$$
 \#\left\{0\le i<H:\ \left|\sum_\ell u_\ell(i)\right|\ge \xi N\right\}
 \ll H\left(\frac{4r^2}{\xi^2 N}\right)^r .                         \tag{5}
$$
[#963 式 (10)](https://github.com/porarrirr/yamamura-conjecture/blob/9b547d3db91960dc350cb3d7ad175ad871e02b21/research/strategies/mixed-grid-layers.md)
の有限 Fourier 重みを用いる。$R=\prod\ell$、$D_0=4HR$ として、
$\mathbb Z/D_0$ で $R^{-2}|\sum_{a=0}^{R-1}\exp(2\pi\mathrm i\, a i/D_0)|^2$
を重みにする。総重みは $4H$、$0\le i<H$ で $4/\pi^2$ 以上。
$R$ の約数 $b\le H$ への射影は一様である。展開した異なる周波数の差が
$D_0/b$ の倍数にはならないからである。$2r$ 次モーメントの各項で
使う相異なる法の積は $H$ 以下なので、一度だけ現れる素数がある項の平均は零。
残る項は高々 $r$ 個の素数を使い、その総数は $N^r r^{2r}$ 以下である。
これで (5) を得る。

### 合成数の法に戻す

各 $s$ の素因数を昇順に並べ、その個数 $k\le k_0=\lceil1/\theta\rceil$
ごとに、左から一座標ずつ一様平均に置き換える。座標 $j$ を置き換えるとき、
他の全素因数を固定し、動かす $\ell$ の二進区間 $[Z,2Z)$ も固定する。
これを一本の列とする。$Z\ge P^\theta/2$ で、他の素因数の積は $P/Z$ 以下。
この積と $j$ から固定した素因数列を復元できるので、$k,j,Z$ ごとに列は
高々 $P/Z$ 本である。列内では $\ell$ から $s$ と $p$ が一意に決まる。

$N<Z/L^6$ 個しか素数がない列は、$k,j,Z$ の全てを合わせても
$O_\theta(P/L^5)$ 個の項しか持たない。これらの置換費用は (1) の個数に
比べて無視できる。残る列では、まだ平均していない他の座標のラベルを全て固定する。
その選択は高々 $P/Z$ 通り。既に平均した座標はそのまま平均し、現在の座標を
平均する前と後の差を各 $\ell$ の $u_\ell(i)$ とする。置換性から平均零である。
$\xi=1/(16 k_0)$ として (5) を適用する。$r=O_{\eta,\theta}(1)$ かつ
$Z^r\ge 2^{-r}H^{1/2}/(2Z)$ より、失う添字は多くても
$H^{1/2}P^{1+o(1)}$ 個である。列とラベルを全て足しても $P^{2+o(1)}$ 倍。
残る添字では実際のラベルを選び、置換の誤差は全体で高々
$k_0\xi+o(1)$。これが (4) である。

$\sigma_p$ には $1<d\mid c^2$ の任意の $C_d$ の積の局所符号と (2) の定数を
使える。実際 $V_a$ の符号は $a\mid c^2$ に対して (2) から $i$ に依存せず、
約数上の反転で $C_d$ も同様である。
$c,I,J$、小さい列の部分集合、法 4 の指定を合わせた選択数は
$2H^\gamma 2^{3\gamma\log H}$ 以下。$3\eta+(1+3\log 2)\gamma<\kappa$ としておく。
これで定理の例外数を得る。

(3)、(4) から各積の平均符号の絶対値は $5/8+o(1)$ 以下、特に正負の符号が
それぞれ定数割合で現れる。負の符号は有理平方を排除する。
$q$ が素数なら $q>c^2$ なので、
$$
 V_{a q}/V_a=\prod_{b\mid a} C_{b q},\qquad
 V_{a q^2}/V_{a q}=\prod_{b\mid a} C_{b q^2}.
$$
この変換は可逆である。これで小さい列を法とする独立性までが示された。

## 5. (1) の証明

[#959 §§5–6](https://github.com/porarrirr/yamamura-conjecture/blob/2acceb15dd7c8db6a517d9678432f23aba90d2c5/research/strategies/local-signed-concentration.md)
の単一周波数に関する方針を使う。短い列から長い列までを扱うため
$K$ が小さい範囲では短区間の素数分布を使う。

### 一つの帯域の分布

$[P/2,2P]$ 上に $0\le W\le1$ を取り、$W(x)>0$ ならある正整数 $e$ で
$|K-e\log x|<1/50$ となるようにする。これは (1) の帯域に十分である。
$U\gg P/L$ とある $\nu>0$ に対して以下を示す。
任意の固定 $A>0$ について
$$
 \sum_{v\le P^\nu}\max_{(a,v)=1}
 \left|\sum_{p\equiv a\bmod v} W(p)\log p-\frac{U}{\varphi(v)}\right|
 \ll_A U L^{-A}.                                                   \tag{6}
$$
また $v\le P^{4/5}$、任意の $a$ について
$$
              \sum_{j\equiv a\bmod v} W(j)
                =U/v+O(P^{1-\nu}/v).                               \tag{7}
$$
左辺は (6) で素数、(7) で整数についての和である。

**$K\le P^{1/1000}$ の場合。**
$P\le\exp(K/e)\le3P/2$ である正整数 $e$ 全てについて
$|K-e\log x|\le 1/100$ の閉区間の合併を取り、$W$ をその指示関数とする。
区間は互いに素で、個数は $e_0$ が含まれることから
$\asymp 1+K/L^2$、各長さは $\asymp P L/K$。総長 $U$ は $\gg P/L$。
(7) は端点誤差で従う。各長さは $P^{0.99}$ 以上なので、
[Timofeev の短区間版、Koukoulopoulos の式 (1.1) に記載](https://dms.umontreal.ca/~koukoulo/documents/publications/shortaps.pdf#page=1)
を各区間に用い、その長さを足して (6) を得る。左端を加える誤差も
法ごと区間ごとに $O(L)$ 以下である。

**$K>P^{1/1000}$ の場合。**
$0\le\psi\le1$ を $(-1/100,1/100)$ に台を持つ滑らかな非零関数とし
$$
 W(x)=\mathbf1_{P<x\le2P}\sum_{j\in\mathbb Z}\psi(L(K/\log x-j)),
 \qquad U=(P/L)\int\psi .
$$
周期関数の Fourier 係数は $O_A(L^{-1}(1+|h|/L)^{-A})$。
絶対和は有界で、$|h|>P$ の尾は $O(P^{-4})$ である。
零周波数では (6) は通常の [Bombieri–Vinogradov 定理](https://dms.umontreal.ca/~koukoulo/documents/publications/shortaps.pdf#page=1)、
(7) は整数の個数から従う。

非零周波数では [van der Corput の微分評価](https://doi.org/10.1016/j.indag.2015.11.009)
の次の帰結を使う。固定 $k\ge2$ と $\lambda>0$ に対し長さ $N$ 以下の区間で
$|f^{(k)}|\asymp T/N^k$、$N^\lambda\le T\le N^{k-\lambda}$ なら
$\sum \exp(2\pi\mathrm i f(j))\ll N^{1-\sigma}$ となる固定 $\sigma>0$ がある。
実際 $k=2$ は $O(\sqrt T+N/\sqrt T)$。$\lambda<1/2$ としてよく、
$k\ge3$ では $T=N^u$ とし $R=\lfloor N^{\max(1-u/2,\lambda/4)}\rfloor$ まで
差分を取る。$h<R N^{-\lambda/8}$ は自明評価、残りの $(k-1)$ 階微分の
パラメータ $Th/N$ は定数倍を除いて $N^{\lambda/4}$ 以上
$N^{k-1-\lambda/4}$ 以下である。差分不等式による帰納で従う。

位相は $hK/\log x$ であり、その $k$ 階微分は
$(-1)^k hK x^{-k}Q_k(\log x)$、
$Q_1(w)=w^{-2}$、$Q_{k+1}=kQ_k-Q_k'$ である。
$Q_k(w)\sim(k-1)!w^{-2}$、$Q_k'(w)\sim-2(k-1)!w^{-3}$。
(7) は $N\asymp P/v$、$T=|h|K/L^2$ として従う。
ここでも以下でも $1\le |h|\le P$、$K\ll P^{2/(\eta\epsilon)}$ なので
十分大きな固定 $k$ を取れる。

(6) の非零周波数に任意の線形位相を加え、von Mangoldt 関数について
切断 $P^{1/8}$ の恒等式
$$
 \Lambda=\mu_{\le}*\log+\Lambda_{\le}
      -\mu_{\le}*1*\Lambda_{\le}+\mu_{>}*(1*\Lambda_{>})
$$
を使う。第2項は寄与せず、第1、第3項では $P^{1/4}$ 以下の積を固定して
残りの変数に同じ微分評価を用いる。係数の総和は各積の逆数で重みを付けて
$O(L^3)$ 以下、対数重みは部分和分で扱える。
最後の項を二進分割し、長い方を $a\asymp M$、短い方を $b\asymp N$ とする。
$M\ge N\gg P^{1/8}$、$MN\asymp P$、係数はともに $O(L)$。
$a$ について Cauchy–Schwarz を使って二乗を展開する。
$|b-b'|\le NP^{-1/2000}$ は自明評価で $O(L^4 M^2N^2 P^{-1/2000})$。
残りの $a$ に関する微分評価のパラメータは
$$
  T\asymp |h|K |b-b'|/(NL^3)
$$
である。これは $Q_k'$ の式による。従って固定の正冪以上で、
長さ $O(M)$ の内和には一様な冪節約がある。線形位相は高階微分で消える。
以上で $\Lambda$ の和は $O(P^{1-\sigma'})$、$\sigma'>0$。
合同条件は加法指標の平均で入れ、高次の素数冪を $O(\sqrt P L^2)$ で引く。
全ての節約より $\nu$ を小さくすれば (6)、(7) が従う。

### 粗い因子への篩と位数

$z=P^\theta$ とし、(6) を法 $8v$ に使う。$p\equiv5\bmod8$ かつ
$s=(p-1)/4$ が全ての奇素数 $\ell\le z$ で割れないようにする。
禁止密度は $1/(\ell-1)$ なので、$W$ の和は
$$
                     \gg U/(\theta L^2).                              \tag{8}
$$
ここで $\log p\asymp L$ を外した。以下では、整数 $w$ に対して
$w,1+4dw$ の両方が $z$ 以下の素因数を持たないという上界篩も使う。
$d$ は $z$ 以下の素因数を持たないので奇素数で禁止類は二つ、2 では一つ。
Mertens の定理で篩積は $\asymp(\theta L)^{-2}$ である。

必要な篩の精度を述べておく。各篩で小さい固定素数を先に正確に扱い、
残りを $(z^{2^{-j-1}},z^{2^{-j}}]$、$j\ge0$ に分ける。
組ごとに禁止密度の総和は高々 4、各密度は高々 $1/2$ とできる。
包除を $2(j+200)$ とその一つ前で切り、上界 $U_j$ と下界 $L_j$ を得る。
全体の上界は $\prod U_j$、下界は
$\prod U_j-\sum_j(U_j-L_j)\prod_{i\ne j}U_i$。
独立積に対して各組の上下差の相対値の和は
$\sum_{j\ge0}e^8 4^{2(j+200)}/(2(j+200))!<1/4$。
展開の法は $z^{1000}$ 以下で、各法の剰余誤差は
$O(1+\log\log P)$ 倍を見込めば十分。
$1000\theta<\min(\nu/2,1/20)$ とすると (8) の誤差は (6) により無視できる。

$s$ が平方自由でない場合は $O(P/z)$ 個以下。
$0<\delta<1/40$ を小さく固定して、
$P^{1/2-\delta}\le d\le P^{1/2+\delta}$ なる約数 $d\mid s$ を持つものを除く。
可能な $d$ は $z$ 以下の素因数を持たないので
$\sum_d 1/d\ll\delta/\theta$。実際、各二進区間 $[Y,2Y)$ では
上記の一禁止類の篩と端点誤差から $O(Y/(\theta L))$ 個である。
$s=dw$ として、各 $d$ で $w,1+4dw$ の二禁止類の篩を使う。
法 $v\le z^{1000}$ の一つの剰余類にある $w$ の $W(1+4dw)$ の総和は
(7) により $U/(4dv)+O(P^{1-\nu}/(dv))$。実際 $4dv<P^{4/5}$。
剰余誤差の和には $2^{\omega(v)}$ を掛けるが
$\sum_{v\le z^{1000}}2^{\omega(v)}/v\ll L^2$ なので十分である。
従って失う重みは合計 $O(\delta U/(\theta^3L^2))$ で、
$\theta$ を決めてから $\delta$ を十分小さくすれば (8) の半分以下となる。

最後に $D<P^{1/2-\delta}$ なら $\operatorname{ord}_p(2)=4D$ なので
$\prod_{j\le4P^{1/2-\delta}}(2^j-1)$ の対数から $O(P^{1-2\delta})$ 個を除けばよい。
$D\mid s$ だから中間範囲は既に除いた。$U\gg P/L$、$W\le1$ から (1) を得る。

## 6. 小さい導手と付値の射影

**素数の選択。** 十分大きい $n$、固定した $0<a<b$ と正の非平方整数 $M$
について、$\log(4M)\le\sqrt{\log n}/4$ なら
$an<p<bn$ で $(M/p)=-1$ となる素数がある。
実際、平方自由部分に対応する非自明な実原始指標 $\chi$ の導手は $4M$ 以下。
$(a,b)$ に台を持つ非負で非零の滑らかな関数 $f$ を固定して
[Petrow, §11 の (11.4)–(11.7)](https://www.homepages.ucl.ac.uk/~ucahpet/IANTnotes2018.pdf#page=81)
の平滑化した素数定理を用いる。
$\sum_p(\log p)f(p/n)\chi(p)$ は例外実零点 $\beta$ があれば
$-n^\beta\int f(x)x^{\beta-1}\,dx$ に $o(n)$ を加えたもの、
なければ $o(n)$ である。誤差は上の導手範囲で一様である。
実際、高さ $\exp(\sqrt{\log n})$ までは例外以外の零点に古典的な零点のない領域、
それより上では Mellin 変換の急減少を用いる。素数冪の寄与は
$O_f(\sqrt n\log^2 n)$。例外項は非正なので、指標を付けない和
$\sim n\int f$ に一致できない。$M<an$ なのでこの区間で零記号は生じない。

**任意の小さい余因子。** $c\le(\log X)^{1/5}$ とする。
$1<d\mid c^2$ に対応する補助整数 $A'_d=\Phi_d(-2)$ のどの非空部分積も非平方である。
実際、選んだ最大の添字を $D$ とする。$D=3$ なら $\Phi_3(-2)=3$ でよい。
$D>3$ なら [Granville, Theorem 1](https://arxiv.org/pdf/1212.6306#page=2)
を $r=2,s=1$、添字 $2D$ で使う。$2^{2D}-1$ に奇付値で現れ、より小さい正の
添字の $2^j-1$ には現れない素数がある。$2^D-1$ を割らないので
$2^D+1=3\prod_{1<d\mid D}\Phi_d(-2)$ を奇付値で割り、$D$ 未満の奇数添字の
因子は全て割らない。この素数が部分積に残る。

各部分積は $2^{c^2}+1$ 以下なので、上の素数選択を $(a,b)=(0.36,0.45)$ に適用できる。
この帯域では $e=1$ で、$A_n$ が単元倍の $(Z(Z+2))^p$ に還元される。
$\Phi_d$ は偶数次、モニック、定数項 1 であり、終結式の乗法性から
$\chi_p(C_d)=\chi_p(A'_d)$ である。ここでは $p\equiv5\bmod8$ を課さず、
全ての $A'_d$ が $p$ より小さいので零記号はない。
これで小さい導手だけの独立性も得た。
$q$ が素数なら第2項と合わせて全導手の独立性が従う。

**付値の射影。** 既に非平方と示した任意の導手積の正の平方自由代表を $M>1$ とする。
$\ell\le b_0\sqrt{\log n}$ だけに奇付値があるなら
$\log M\le (1+o(1))b_0\sqrt{\log n}$ なので $b_0=1/10$ が使える。
上の素数選択を $(a,b)=(3/4,9/10)$ に適用する。
しかしこの第1帯域では $A_n$ は単元倍の $Z^p$ に還元され、
$\Phi_d(0)=1$、$\varphi(d)$ は偶数なので全ての $C_d$ は平方単元である。
これは $(M/p)=-1$ に反する。この議論は小さい列を掛けた積にも適用できる。

## 7. 限界

定理の例外数は指定した一つの根が例外である可能性を残す。
特に §4 のモーメントは全列で負の符号が一度も現れない個別の添字を排除しない。
上で分離した平方類の組数を増やしても、この論理的な問題は残る。
次に必要なのは、指定した残余根で $V_{m^2}$ 自体の平方性を排除することである。

## 8. 検証範囲と再現

[ShortMixedLayers.lean](../../Yamamura/Research/ShortMixedLayers.lean) の
`disjoint_roots` は §3 の反射で $A^2=-1\ne1$ のときに
$(AY)^a=(A/Y)^b=-1$ が同時成立しないことを証明する。
`mixed_sum_bound` は符号が $\pm1$ で第2因子が置換に不変である場合の
反射不等式を有限和で証明する。Weil 評価、素数の選択、例外数と
実際の導手への適用は紙上の議論である。

[有限検算](../../Yamamura/Research/check_short_mixed_layers.py) は Python 3.12.16 の
標準ライブラリだけを用いる。$c=1,9,15$ について、$cq>\sqrt{13\cdot2^{1201}}$
となる最初の奇数 $q$ から連続する 256 個の奇数 $q$ を取った。
全て $6\cdot2^{1202}\le(cq)^2<7\cdot2^{1202}$ に入る。
$5000<p\le500000$ の共通第2帯域素数のうち、$p\equiv5\bmod 8$ で
$s=(p-1)/4$ が $c$ と互いに素な平方自由の**合成数**、$D>\sqrt p$ のものを全て使った。
各 $n=(cq)^2$ で $V_a$（$1<a\mid c^2$）と $V_{aq},V_{aq^2}$（$a\mid c^2$）
の符号行列を作り、(2) の Euler 判定と幾何和の倍加・Jacobi 記号を照合した。
いずれの標本でも全列が独立だった。

| $c$ | 共通素数の個数 | $(c,q)>1$ の項数 | 各項の階数 | $V_n$ の負符号数の最小値 |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 217 | 0 | 2 | 92 |
| 9 | 110 | 86 | 14 | 40 |
| 15 | 84 | 119 | 26 | 29 |

これは合成数の法で実際の符号を確認する有限例である。
$q$ の素数性は検査しておらず、$q$ が合成数のときに全ての $C_d$ が
独立であるという結論は得られない。この例から定理の暗黙の定数も求まらない。

リポジトリ直下で Lean 4.36.0 と固定された Mathlib を使用する。

~~~sh
lake exe cache get
lake build Yamamura.Research.ShortMixedLayers
python3 Yamamura/Research/check_short_mixed_layers.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/short-mixed.json
~~~
