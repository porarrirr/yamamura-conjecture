# 与えた素数の小素数での局所平方類を保ち、二つの円分ノルムの符号を同時に指定する

[親 issue #1](https://github.com/porarrirr/yamamura-conjecture/issues/1) の target に対する数学的研究。紙上の証明案。
[前稿 #829](https://github.com/porarrirr/yamamura-conjecture/blob/83f23073a0a779e4005d24ae62540c429ff21cf0/research/strategies/sublog-root-windows.md)
の平方乗数による平均化と、
[既存の二行の評価](https://github.com/porarrirr/yamamura-conjecture/blob/4a3c58c62a6a72c4810aea46355aba8e7a3e35c2/research/strategies/private-order-log-cut.md)、
[小素数での局所平方の構成](https://github.com/porarrirr/yamamura-conjecture/blob/0bf869b2d7ad6362aa33e75784e5bb54211aeab7/research/strategies/growing-local-square-deserts.md)
を使う。任意の既存の素数から出発して小素数での両方の平方類を保存する。
追加の各素数で四通りの符号を同時に指定し、素数を母集団とする相対頻度を上下から評価する。
最後に、与えた数を動かさずに判定する有限証明書を示す。

## 1. 主張

$q$ を奇素数、$n=q^2$、$F_n=1+\sum_{j=1}^n Z^j/j$、
$L=\operatorname{lcm}(1,\ldots,n)$ とし
$$
 R(q)=\operatorname{Res}(\Phi_q,LF_n),\qquad
 S(q)=\operatorname{Res}(\Phi_{q^2},LF_n),\qquad W(q)=R(q)S(q).
$$
$F_n'=\Phi_q\Phi_{q^2}$ なので
$\operatorname{disc}(F_n)=(q/L^{(n-1)/2})^2W(q)$。
両ノルムは非実根の共役対の積で正である。分離性とガロア群への接続は
[#796 の galois_iff_units](https://github.com/porarrirr/yamamura-conjecture/blob/4fafec407a57c49a87e9e27fb822d365e5db8242/Yamamura/Research/OddSquareReduction.lean)
による。strict Q3 は $6\cdot2^k<4n<7\cdot2^k$ となる $k$ があることを表す。

**定理.** $32/37<\gamma<1,\ 0<\alpha<\gamma/3$ を固定する。
十分大きい任意の素数 $q_0=X$ で $q_0^2$ が strict Q3 に入るものを取る。
定数 $c>0$ を十分小さく、$B$ を十分大きく固定し、
$$
 Y=c\sqrt{\log X},\qquad r=\left\lfloor c\frac{\log X}{\log\log X}\right\rfloor .
$$
次の対象を取れる。

* $X$ を一端として長さ $X^\gamma$ の片側区間 $I$。端点のうち $X$ 自身を除いてよい。
  同一の strict Q3 内にあり、ある $M=X^{O(c^2)}$ に対し、
  $\mathcal Q=\{q\in I:\ q\text{ は素数},\ q\equiv q_0\bmod M\}$ とする。
  各 $q\in\mathcal Q$ で $R(q),S(q)$ は **各素数 $l\le Y$ でそれぞれ $R(q_0),S(q_0)$ と同じ局所平方類** に属す。
* 相異なる $r$ 個の素数 $p_i\sim(\log X)^B$。全 $q\in\mathcal Q$ に対し
  $R(q),S(q)$ はこれらの素数で単元である。任意の
  $\sigma\in(\{\pm1\}^2)^r$ に対し
  $$
  \frac{\#\{q\in\mathcal Q: ((R(q)/p_i),(S(q)/p_i))_{i=1}^r=\sigma,\
   l\nmid W(q)\ \text{for all primes } l\le X^\alpha\}}{\#\mathcal Q}
       \asymp 4^{-r}. \tag{1}
  $$
  括弧は Legendre 記号である。定数は $q_0,\sigma$ に依存しない。各指定の分子は
  ある $\tau>0$ に対し少なくとも $X^{3\alpha+\tau}$ になる。

例えば $\gamma=0.95,\ \alpha=0.30$ が使える。
負を 1 とする二進行列で二行の階数が 2 なら、$R,S,RS$ はいずれも非平方。
従ってこれら三つはそれぞれ $X^\alpha$ を超える奇付値素数を持ち、
二つのノルムを合わせると異なる素数が少なくとも二つ必要になる。
$RS$ だけで二つとは結論しない。判別式が非平方なのでガロア群は $S_{q^2}$。

**相対例外数.** $\mathcal Q$ の中でこの階数が 2 にならないか、
$X^\alpha$ 以下の素因数が $W$ に存在する割合は $O(2^{-r})$。
実際、行の零または二行の一致が起きる指定は高々 $3\cdot2^r$ 通りで、
小素因数を持つ例外は後述の通り冪の割合しかない。
さらに任意の指定した $s$ 個の有理数の平方類を除いた商でも、
階数が 2 にならない割合は $O(2^{s-r})$。
各素数で付値を除いた単元部分に二次指標を適用すれば、指定した類の像は高々 $2^s$ 個であり、
二行の三つの非自明な結合のどれかがその一つに一致する指定は高々 $3\cdot2^{r+s}$ 通り。
特に元の $R(q_0),S(q_0)$ を指定できる。

## 2. 元の局所データを固定する

奇素数 $l\le Y$ で、$e_l=\lfloor\log_l(q_0^2)\rfloor$、
$h_l=\lfloor q_0^2/l^{e_l}\rfloor$ とする。
先頭桁の変更点を次数で書くと $a l^j$（$1\le a<l$）である。
strict Q3 の両端も $3\cdot2^{k-1},7\cdot2^{k-2}$ の形で含める。
$[X^2/2,2X^2]$ にある異なる二変更点 $U,V$ は
$$
 |U/V-1|\ge \exp(-C(1+\log Y)^3\log\log X)=X^{-o(1)}.
$$
実際 $U/V=(a/b)l^j l'^{-j'}$ に
[Matveev の定理の正有理数の場合](https://math.colgate.edu/~integers/s84/s84.pdf#page=3)
を適用する。底は三個以下、高さは $O(1+\log Y)$、指数は $O(\log X)$。
1 の底は落とし、同じ底はまとめる。$X^2$ 自体はこれらの変更点でない。
平方根に戻しても距離は $X^{1-o(1)}$ 以上なので、少なくとも片側で長さ $X^\gamma$ にわたり全桁を保てる。

$H_h(Z)=\sum_{j=1}^h Z^{j-1}/j$ とすると
$l^{e_l}F_n\equiv(ZH_{h_l}(Z))^{l^{e_l}}\pmod l$。
$\mathbb F_l$ 上で $H_{h_l}$ の相異なる既約因子の次数を重複を許すリスト $D_l$ に入れ、
$$
 M=2\prod_{2<l\le Y,\ l\ {\rm prime}}\left(l\prod_{f\in D_l}(l^f-1)\right)
$$
とする（各 $l$ の内側にその $f$ の積を取る）。
$\sum_{f\in D_l} f\le l-2$ より $\log M\ll\sum_{l\le Y} l\log l\ll Y^2$。
個々の $l^f-1$ は $X^{o(1)}$ 以下で、$(q_0,M)=1$。

$\alpha_0$ をその既約因子の根とする。$\alpha_0\ne1$ なら位数は $l^f-1$ を割り、
$q,q_0$ より小さい。よって $\Phi_q(\alpha_0)=G_q(\alpha_0)$ と
$\Phi_{q^2}(\alpha_0)=G_q(\alpha_0^q)$ はいずれも零でなく、
$q\bmod M$ で決まる。ただし $G_j=1+\cdots+Z^{j-1}$。
$\alpha_0=1$ で両方 $q\bmod l$、零では両方 1。
終結式の残る最高次係数および $L/l^{e_l}$ は偶数乗になる。
従って各ノルムの単元平方類は保存される。

2 では $t=2^{k-2}$、$y=\zeta^t$ とすると strict Q3 で
$$
 2^k F_n(\zeta)/y^4\equiv 1+2(y^{-2}-y^2)+4(y^{-3}+y^{-1}+y)\pmod8 .
$$
逆数対で掛けると $1+4(y^4+y^{-4}+y^3+y^{-3})$。
$y\mapsto y^3,y^4$ は各原始根集合を置換するので、括弧を全対で足すと
$2\mu(d)$（$d=q,q^2$）となる。従って両ノルムは個別に $1\bmod8$。
以上で小素数での主張が示された。

## 3. 互いに素な大きい周期を短い素数区間から選ぶ

$P_0=(\log X)^B$、$e$ を $\log(X^2/2.4)/\log P_0$ に最も近い整数とし、
$$
 \mathcal I=((X^2/2.6)^{1/e},(X^2/2.4)^{1/e}],\qquad
 P=(X^2/2.4)^{1/e},\quad w=|\mathcal I|.
$$
$P\sim P_0$、$w\asymp P/e=P^{1-1/B+o(1)}$。
全 $p\in\mathcal I$ で $2p^e<q^2<3p^e$ が $q_0$ と区間全体で成り立つ。

**補題.** ある固定の小さい $\theta,\delta>0$ を先に選び、$B$ を十分大きく取ると
$\gg_\theta w/(\log P)^2$ 個の素数 $p\in\mathcal I$ が
$$
 p\equiv3\bmod8,\quad (p-1)/2\text{ の全素因数が }z=P^\theta\text{ より大きい},\qquad
 d_p=\operatorname{ord}_p(-2)>P^{1/2+\delta}
 \tag{2}
$$
を満たす。

使う素数分布は [Timofeev, Theorem 1 の系](https://doi.org/10.1070/IM1988v030n02ABEH001013)。
$B>100$ とすれば長さ $w$ は $P^{3/5}(\log P)^{2(A+64)+1}$ より大きく、
法 $P^{1/4}$ までは $wP^{-1/2}(\log P)^{-A-64}$ 以下である。
従って von Mangoldt 重みで法ごとの最大誤差の和が $\ll_A w/(\log P)^A$。
素数冪除去の総誤差は $O(P^{3/4}\log^2 P)$ で足りる。

以下の篩は [#829 §4](https://github.com/porarrirr/yamamura-conjecture/blob/83f23073a0a779e4005d24ae62540c429ff21cf0/research/strategies/sublog-root-windows.md)
と同じ有限包除である。奇素数 $\ell\le z$ の禁止事象の局所密度を
$1/(\ell-1),1/\ell,2/\ell$ の一種類とする。
$z^{2^{-j-1}}<\ell\le z^{2^{-j}}$ ごとに包除を $k_j=2(j+C)$ と $k_j-1$ 次で切り、
上界を $U_j$、下界を $L_j$ とする。
全体には $\prod U_j$ と $\prod U_j-\sum_i(U_i-L_i)\prod_{j\ne i}U_j$ を使う。
各組の密度和は有界かつ生存積は正定数以上なので、
独立主項での差は各組で $O(C_0^{k_j}/k_j!)$。$C$ を大きく固定すれば
全体の主項は生存積の上下定数倍になる。法は $z^{\sum k_j2^{-j}}\le P^{1/10}$ となるよう
$\theta$ を固定し、誤差は法ごとの絶対誤差和の $O(\log\log P)$ 倍で足りる。
素数定理と部分和分で生存積は順に $1/\log P,1/\log P,1/(\log P)^2$ の定数倍。

まず $p\equiv3\bmod8$ に重み $\log p$ を付け、$\ell\mid p-1$ を禁ずる。
法 $8s$ の一既約類で密度 $1/(\ell-1)$、主項の基準量 $w/4$。
上記の定理と下界篩より位数条件を課す前に $\ge c_\theta w/(\log P)^2$ 個残る。
$d_p<P^{1/2-\delta}$ なら $\prod_{j\le P^{1/2-\delta}}|(-2)^j-1|$ を割るので
該当する素数は $O(P^{1-2\delta})$ 個。

残る除外範囲 $P^{1/2-\delta}\le d\le P^{1/2+\delta}$（$\delta<1/100$）で
小奇素因数を持たない $d$ は各二進区間 $(D,2D]$ に $O_\theta(D/\log P)$ 個。
これは密度 $1/\ell$、各法の誤差 $O(1)$ の上界篩である。
従ってそれらの $\sum 1/d\ll_\theta\delta+1/\log P$。
各 $d$ に対し $p=du+1\in\mathcal I$ が残るには
$\ell\nmid u(du+1)$ がすべての小奇素数で必要。密度 $2/\ell$、
各法 $s$ の誤差 $O(2^{\omega(s)})$、区間長は $w/d\gg P^{0.46}$ なので
上界は $O_\theta(w/(d\log^2 P))$。従って $\delta$ を十分小さく固定し、
その後 $1/B<\delta$ とすれば、除外分は元の下界の半分以下となる。

ここで $\log X=P^{1/B+o(1)}$ かつ $r\ll\log X$。
$2/B<\theta$ として、$M$ または既に選んだ周期にある素因数 $\ell>z$ を避ける。
各素因数は $p\equiv1\bmod\ell$ を高々 $w/z+1$ 個しか除かず、素因数は
$O(\log X)$ 個だから、$r+1$ 個の周期を $M$ および互いに素に選べる。
どの $d_p$ も $(p-1)/2$ を割る奇数である。

## 4. 一つの素数で四通りの符号を作る

選んだ $p$ で $x=-2\in\mathbb F_p^\times$、$d=d_p$、$f(t)=\chi_p(3(1-x^t))$ とする。
$G_q,G_{q^2}$ は偶数次モニック、$p^eF_n\equiv Z^{p^e}(1+Z^{p^e}/2)\pmod p$ なので
$$
 \chi_p(R(q))=f(q),\quad \chi_p(W(q))=f(q^2),\quad
 \chi_p(S(q))=f(q)f(q^2).
$$
実際、終結式で $G_j(-2)$ の符号だけが残る。$q>P$ なので $q$ は $d$ の単元で零符号がない。
$x$ は平方、$-1$ は非平方なので $f(-t)=-f(t)$。よって
$t\mapsto-t$ は $f(t^2)$ を保って $f(t)$ だけ反転する。
単元上で $f(t^2)$ の平均が $O(P^{-\delta/8})$ であることを示せば、
各 $(\chi_p(R),\chi_p(S))$ の割合は $1/4+O(P^{-\delta/8})$ となる。

$\delta<\theta$ も要求し、$U=\lfloor P^{\delta/4}\rfloor$、
$A(v)=U^{-1}\sum_{a\le U}f(a^2v)$ とする。$1\le a\le U$ は法 $d$ で可逆。
$J=(p-1)/d$ とすると $y\mapsto y^J$ は $\mathbb F_p^\times$ から $\langle x\rangle$ への等重複の全射。
$a<b$ の相関には
$(1-y^{Ja^2})(1-y^{Jb^2})$ の二次指標和が現れる。両因子の根はそれぞれ単純で、
後者の方が多いので積は定数倍を許しても平方でない。
[Weil の乗法指標和評価](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35)
から、零を除いた平均は $O(JU^2/\sqrt p)$。従って
$$
 \frac1d\sum_{v\bmod d} A(v)^2\ll U^{-1}+U^2\sqrt p/d\ll P^{-\delta/4}.
$$
単元上の $f(t^2)$ の平均は $A(t^2)$ の平均に等しい。
$d$ の素因数は重複込みで $1/\theta$ 個以下、$d/\varphi(d)=O_\theta(1)$、
単元の二乗の逆像は高々 $2^{1/\theta}$ 個なので Cauchy–Schwarz で主張を得る。
$B\delta/8>2$ とすれば、$r$ 座標で掛け合わせても各指定の割合は
$(1+o(1))4^{-r}$。ここまでは既約剰余類を均等に数えた。

## 5. 素数を数えるときの例外零点

$D=M\prod_{i=1}^{r+1}d_i$ とする。小さい固定の $\eta>0$ について
$\gamma-3\eta/2>\max(32/37,3\alpha)$ とする。
$\log D\le O(c^2\log X)+(r+1)\log P$ なので $B$ 決定後に $c$ を縮めれば $D\le X^\eta$。
$I=(x-h,x]$、$h=X^\gamma$ と書く。端点を一つ変える影響は以下の下界に対し無視できる。

[Thorner–Zaman, Theorem 1.1 と (1.2)](https://arxiv.org/pdf/2108.10878)
を法 $D$ の既約類 $a$ ごとに使う。主項は $\lambda_a h/\varphi(D)$ で、例外零点がなければ
$\lambda_a=1$、あれば対応する非自明な実指標 $\chi$ と零点 $\beta$ について
$$
 \lambda_a=1-\chi(a) h^{-1}\int_{x-h}^x t^{\beta-1}\,dt .
$$
$1-\beta\gg D^{-1/2}$ より $\lambda_a\gg D^{-1/2}$。従って定理の必要な主項の下限を満たす。
同定理の指数誤差の分母は $\log D+o(\log X)$ なので、$\gamma$ との余裕を固定した上で
$\eta$ をさらに小さくすれば相対誤差は $1/2$ 未満。$\log q\sim\log X$ で重みを除ける。

**一座標を自由に残す理由。** $a\equiv q_0\bmod M$ を保つ。
$\chi$ が新しい周期のどれかで非自明なら、その一つを自由座標にして残りの $r$ 個に符号を指定する。
自由座標の全単元を足すと $\chi$ の項は消える。$\chi$ が $M$ のみに依存するか例外零点がなければ
どれを自由にしても $\lambda_a$ は全指定で同じ。
従って、どちらの場合も指定した類の主項総和と全体の主項総和の比は
§4 の均等計数の比に等しい。この選び方は符号の指定に依存しない。
これで小素因数を除く前の (1) を得る。一指定の素数の個数は少なくとも
$$
 \gg 4^{-r}\frac{h}{D^{3/2}\log X}\ge X^{\gamma-3\eta/2-o(1)}
$$
である（右辺で $D\le X^\eta$ を使った）。

## 6. 小さい素因数を一括して除く

$T=\lfloor X^\alpha\rfloor$ とする。素数 $l\le T$ が $W(q)$ を割れば、
§2 の還元により、位数 $q$ または $q^2$ の元が $H_h$ の根になる。
ここでは $e=\lfloor\log_l(q^2)\rfloor,\ h=\lfloor q^2/l^e\rfloor$。
その元の剰余次数は $1\le f\le h-1<l$。特に **$q\mid l^f-1$** が必要である。
よって該当するどの $q$ も、$q$ に依存しない正整数
$$
 E(T)=\prod_{b=2}^T\prod_{f=1}^{b-1}(b^f-1)
$$
を割る。$\log E(T)\ll T^3\log T$ だから $q\asymp X$ の除外は総計 $O(X^{3\alpha})$ 個以下。
これは一指定の下界に比べても冪だけ小さく、(1) を示す。
なおこの議論だけで、全素数 $q$ のうち相対密度 1 では
$W(q)$ の**最小素因数**が $q^{1/3-\varepsilon}$ を超える（任意の固定 $0<\varepsilon<1/3$）。
実際、二進区間ごとに $T=\lfloor(2X)^{1/3-\varepsilon}\rfloor$ として素数定理を使えばよい。
この最小素因数の評価は単独では奇付値を保証しない。

## 7. 既存の局所平方条件を全て満たす場合

$x_0=\sqrt{(8/5)2^k}$ の近くで §2 の変更点を避けた長さ $x_0^\gamma$ の区間を選び、
$Y=2c\sqrt{\log x_0}$ として同じ $M$ を作る。
$q_0\equiv1\bmod M$ の素数がこの区間に存在することは §5 の定理を法 $M$ に使えば従う。
そのとき各小奇素数で §2 の $G_{q_0}(\alpha_0),G_{q_0}(\alpha_0^{q_0})$ は両方 1。
従って $q_0$ で両ノルムはすべての小素数で局所平方であり、
そこから §1 によって同じ条件を満たす素数の族と独立な追加符号が得られる。

さらに、§1 の最初の $r-2$ 列を全て $(+,+)$ とし、最後の二列だけ
$(-,+),(+,-)$ に指定してよい。これで最初の全検査を通る**同じ素数**について
両ノルムの独立性と判別式の非平方性が従う。
ここでの局所符号は二つのノルムの Legendre 記号であり、
[#810 の Smith 作用の指標積](https://github.com/porarrirr/yamamura-conjecture/blob/5526f576a7cdf9a01446050c9a8c351917a8bbb0/research/strategies/actual-simultaneous-signs.md)
とは区別する。$W$ の奇付値を得た項では、全スカラーなら
[#813 の平行移動](https://github.com/porarrirr/yamamura-conjecture/blob/2a56fb2d6009c76f7ef9dfd00841b09b06ef388e/research/strategies/scalar-translate-reciprocity.md)
を適用できる。

## 8. 一つの素数を動かさない検算

[標準ライブラリの再現スクリプト](../../Yamamura/Research/check_prime_packet_prescription.py) で
$X_0=5\cdot 2^{258}$ として、$X_0^2$ の各奇素数 $l\le31$ での先頭桁を $h_l$ とし、
$$
 D_0=\operatorname{lcm}\left(2^{131},\ l,\ l^j-1:
       3\le l\le31\text{ prime},\ 1\le j<h_l\right)
$$
とする。$h_l=1$ でも $l$ 自体は含める。
$q_i=(\lfloor X_0/D_0\rfloor+1+i)D_0+1$、$0\le i<100000$ を順に調べ、
107 と 1019 での四符号の各指定につき最初に証明できた素数を一つ採用した。
各素数の証明は $b^{(q_i-1)/2}\equiv-1\pmod {q_i}$ で行う。
各素因数上の $b$ の位数が $2^{131}$ の倍数で、$2^{262}>q_i$ だからである。
全16個で strict Q3、両ノルムの 31 以下での局所平方性、二行の階数 2 を別途検算した。

特に全符号が正になる $i=2627$ の素数（証明の底 $b=41$）は

```
2315841784746323917524597801832019790358908139821843590934910714364603651850241
```

である。**この同じ $q$** に対して次を得た。

| 素数 $p$ | $2p^e<q^2<3p^e$ の $e$ | $R$ の符号 | $S$ の符号 |
|---:|---:|:---:|:---:|
| 107 | 77 | + | + |
| 1019 | 52 | + | + |
| 101 | 78 | + | − |
| 619 | 56 | − | + |

また $g=\gcd(q-1,\operatorname{lcm}(1,\ldots,100000))$ とし、
10 万以下の全 9592 素数 $l$ で $l^g\not\equiv1\pmod q$ を全16個につき確認した。
§6 の $f$ が存在すれば $\operatorname{ord}_q(l)\mid g$ になるので、これで両ノルムの
10 万以下の素因数をすべて排除できる。従って各 $q$ で $W$ の奇付値素数が
10 万より上に実在する。ここで検査に用いた 101 や 619 自身の付値は零。

## 9. 同じ底の無限個の指数に延ばす

§6 で $q\mid E(T)$ をすべて取り除いても (1) は成立する。
この強い条件で残った各 $q$、または §8 の各 $q$（この場合 $T=100000$ で
素数の底 $b$ のみを検査する）を一つ固定する。
$m=q^a,\ n=m^2,\ L_n=\operatorname{lcm}(1,\ldots,n)$ とし、
$$
 R_a=\operatorname{Res}(G_m,L_nF_n),\qquad
 S_a=\operatorname{Res}(G_n/G_m,L_nF_n).
$$
すると **全ての $a\ge1$** に対して $R_aS_a$ は $T$ 以下の素因数を持たない。
実際、§6 で根の位数が $q^j$（$1\le j\le2a$）に変わっても、
$q\mid l^f-1$ が必要な点は同じである。

さらに $a=1$ のときの strict Q3、§2 の小素数での両平方類、追加の全符号を
同時に再現する $a$ は、1 を含み、間隔が有界な無限集合をなす。
対象とする有限素数集合を $C$ とする。§8 では 31 以下、107、1019 および
各 $q$ の階数 2 の検査に使った二素数を入れる。
各奇素数 $l\in C$ で $a=1$ の桁から §2 と同じ $l$ および $l^f-1$ を取り、
その最小公倍数を $M_*$ とする。追加素数では桁が 2 なので $f=1$ だけ。
いずれも $q$ と互いに素である。$b=\varphi(M_*)$ として
$a=1+bj$ とすれば $m\equiv q\bmod M_*$。
あとは
$$
 j\left(2b\log_l q\right)_{l\in C}\pmod1
$$
が原点に十分近ければ、全ての先頭桁と strict Q3 が初期状態を保つ。
どの初期値も桁の境界にはない。§2 の二つの式は $G_m$ と
$G_n/G_m=G_m(Z^m)$ にそのまま適用できる。2 での逆数対の計算も
各 $\Phi_{q^i}$ で個別に成立する。

この回帰は対数間の独立性を必要としない。上のベクトルを $v$、原点の小さい対称開近傍を $U$ とする。
整数倍の閉包はコンパクトで $\{iv+U:i\in\mathbb Z\}$ の有限部分で覆える。
よって各整数 $j$ に対し有限個の $i$ のどれかで $(j-i)v\in U$ となり、正の回帰時刻の間隔は有界。
§8 の全16個の底では、この指数集合で $R_a,S_a$ が独立で、
$R_aS_a$ に 10 万より大きい奇付値素数が存在し、ガロア群は $S_{q^{2a}}$ となる。
全指数についての非平方性までは導かない。

## 10. 検証範囲と未解決点

[Lean モジュール](../../Yamamura/Research/PrimePacketPrescription.lean) で、反転による二符号の計数恒等式、
自由座標での符号和の消滅、位数の整除から $E(T)$ の整除へ移る箇所を証明した。
解析的評価、終結式からの接続、具体例は Lean 外である。
Lean/Mathlib 4.36.0、Python 3.14.5。次を実行した。

```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 Yamamura/Research/check_prime_packet_prescription.py
lake env lean Yamamura/Research/PrimePacketPrescription.lean
python3 scripts/verify.py --report .lake/prime-prescribe.json
```

8 テスト成功。整数検算は 6.46 秒、最大常駐 20,250,624 bytes。
プロジェクトの検証は 4196 ジョブ、両モジュールの kernel replay と import・公理監査が成功。
研究モジュールは直接 9、推移的 2666 imports。48.11 秒、最大常駐 2,550,054,912 bytes。

**残るのは元の $q_0$ 自身である。** その小素数での情報をすべて保った上で、
追加の符号を任意に指定して近くの素数を作れる。全て正となる指定も可能であり、
局所データの一致だけでその近くの素数から $q_0$ に結論を移すことはできない。
これは元の Smith 指標積が同時に正になる例の構成でも、その全称的排除でもない。
次の課題は固定した $q_0$ で、二ノルムの奇付値の台の対称差が空でないことを示すこと。
