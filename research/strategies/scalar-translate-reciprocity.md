# スカラー作用で相殺した二次指標を平行移動で分離する

[親 issue #1](https://github.com/porarrirr/yamamura-conjecture/issues/1) の探索段階の目標。
[前稿 #810](https://github.com/porarrirr/yamamura-conjecture/blob/5526f576a7cdf9a01446050c9a8c351917a8bbb0/research/strategies/actual-simultaneous-signs.md)
の全スカラーの場合を扱う。以下は紙上の証明である。

従来の $1-X^a$ に対して指標積が全部 $+1$ でも、$1-4u/X$ に移すと
**奇付値素数が存在する限り、有効な $u$ の少なくとも 3 分の 1 で積が $-1$**
となる。割合は一周期で測る。さらに重なりのない素数だけを取り出す場合には
Smith の符号補正が不要になり、負の割合は存在時に正確に $1/2$ となる。
下で最初の負符号までの有限上界も与える。
元の検査だけでの矛盾も、奇付値素数の無条件の存在も主張しない。

## 1. 検査に使う整数

奇数 $m\ge3$、$n=m^2$、
$F_n=1+\sum_{k=1}^n X^k/k$、$L=\operatorname{lcm}(1,\ldots,n)$、$A=LF_n$、
$G=1+X+\cdots+X^{n-1}$ とする。二進区間の制限は不要。
$R_0=\prod_{1<d\mid n}\mathbb Z[\zeta_d]$ のべき基底で $A$ 倍の行列を $P$ とし、
$$
 W=\det P=\operatorname{Res}(G,A),\qquad
 \operatorname{disc}(F_n)=(m/L^{(n-1)/2})^2W .
$$
$A\bmod 2$ は単項式で、ノルムは共役対の積だから $W$ は正の奇数。
$\mathcal O=\{p:v_p(W)\text{ が奇数}\}$ とおく。

$\Delta$ は $P$ の $(n-2)$ 次小行列式の最大公約数とする。
$E=\operatorname{adj}(P)/\Delta$、$V_p=\operatorname{im}(E\bmod p)$。
以下の二つを区別する。

* $p\mid W,\ p\nmid\Delta$ なら $P\bmod p$ の核が一次元である。
  これを **単純な素数** と呼ぶ。$V_p$ はこの核に等しい。
* $p\mid\Delta$ なら核は二次元以上でも $V_p$ は一次元になり得る。
  このときも $p\in\mathcal O$ なら下の一般の検査に含める。

前稿のスカラー条件 $\dim V_p=1$ を全 $p\in\mathcal O$ に仮定する。
素数冪次数では元の全検査の通過から、混合次数では単独成分の $1+X$ の検査も含めて得られる。
実際 $X$ 倍は各成分で巡回行列であり、各固有空間は高々一次元。
ある一成分だけで $1+X$ を用いれば、その成分では固有値 1 を持たず他成分では恒等である。
従って各 $V_p$ は唯一の成分 $d_p$ に属し、$X$ の作用を
$x_p\in\mathbb F_p^\times$ と書ける。$x_p^n=1$ である。

導手集合 $I\subseteq\{d>1:d\mid n\}$ を選ぶ。全体でも一つでもよい。
$G_I=\prod_{d\in I}\Phi_d$、$\mathcal O_I=\{p\in\mathcal O:d_p\in I\}$ とする。
$u\ge0$、$t=4u$ に対し
$$
 B_d=\begin{cases}1-t/\zeta_d&d\in I,\\1&d\notin I,\end{cases}
 \qquad J_I(u)=\left(\frac{A(t)}{G_I(t)}\right).
$$
右辺は Jacobi 記号で分母 1 の値を 1 とする。
$J_I(u)\ne0$ を **有効** と呼ぶ。これは $B$ が $R_0/AR_0$ 上可逆であることと同値。
実際、非可逆ならある奇素イデアルで $A(\zeta_d)=0$ かつ $\zeta_d=t$ が剰余体で成り立つ。
逆に $p\mid\gcd(A(t),\Phi_d(t))$ なら $\zeta_d\mapsto t\bmod p$ がそのような素点を与える。

**相互法則の計算。** 有効なとき
$$
 J_I(u)=
 \prod_{d\in I}\prod_{\mathfrak p\mid A(\zeta_d)}
  \chi_{\mathfrak p}(1-t/\zeta_d)^{v_{\mathfrak p}(A(\zeta_d))}. \tag{1}
$$
[前稿で用いた二次 Hilbert 記号の積公式](https://github.com/porarrirr/yamamura-conjecture/blob/9d9db3af3603a3fa27f7a629ce87507d82922b43/research/strategies/cyclotomic-uniformizer-reciprocity.md)
を $A(\zeta_d),B_d$ に適用する。2 上では両方単元で $B_d\equiv1\bmod4$、
従って 2 進記号は 1。複素点も 1。奇素点で $A$ を割る部分は (1) の右辺。
残る $B_d$ を割る素点はすべて剰余次数 1 で $A$ は $A(t)$ と合同。
$N(B_d)=\Phi_d(t)$ よりその積が左辺になる。分岐点もこの計算に含まれる。

## 2. 行列式を使わずにスカラーの積を得る

[前々稿 #805 の §§2–3](https://github.com/porarrirr/yamamura-conjecture/blob/1bcf230427f27463f0dd3a8ba6f47e05c28eda00/research/strategies/odd-square-smith-reciprocity.md)
の手順を $B$ に適用する。再現のためまとめる。$N=n-1$、$\Delta_i$ を $P$ の
$i$ 次小行列式の最大公約数、$\Delta_0=1$ とする。
$$
 t_j=\Delta_{N-j+1}/\Delta_{N-j}\quad(2\le j\le N),\quad
 t_{N+1}=1,\quad g_j=t_j/t_{j+1},\quad
 Y=\prod_{j\ge3,\ j\text{ 奇数}}g_j .
$$
$E_j$ は $P$ の $(N-j)$ 次の符号付き余小行列式を転置して
$\Delta_{N-j}$ で割った行列で、$E_1=E$。
整数線形形式 $\ell_j(E_j)=1$ を選び $a_j=\ell_j((\bigwedge^j B)E_j)$ と置く。
$Y$ のうち $a_1$ を割る素数の冪をすべて除いた部分を $c$ とし、
$$
 S_I(u)=\left(\frac{a_1}{c}\right)\prod_{j=2}^{N}\left(\frac{a_j}{g_j}\right),
 \qquad D_I(u)=J_I(u)\, S_I(u).
$$
ここに $W$、その素因数分解、最大の不変因子はいずれも現れない。
$J_I=0$ なら $S_I$ を計算せず除外する。

**定理 1.** 有効な $u$ では
$$
 \boxed{D_I(u)=\prod_{p\in\mathcal O_I}
        \left(\frac{1-4u/x_p}{p}\right).} \tag{2}
$$
実際、(1) は前々稿の行列式の層ごとの記号の積そのもの。
証明中だけ $g_1=t_1/t_2$ を補えば
$J_I=(a_1/g_1)\prod_{j\ge2}(a_j/g_j)$、$W=g_1Y\times\text{平方}$。
$p\in\mathcal O$ では $BE\equiv \alpha_p E\bmod p$ で
$\alpha_p=1-4u/x_p$ または 1 だから $a_1\equiv\alpha_p\ne0$。
よって $Y/c$ の素因数は $g_1$ と互いに素で $W$ の付値は偶数。
従って $g_1c$ と $W$ の奇付値の台は一致し、(2) を得る。
特に $D_I=-1$ は判別式の非平方証明書である。

## 3. 相殺の上限

**定理 2.** $u$ を $\operatorname{rad}(W)$ の完全剰余系で動かす。
有効なものに限ると、$\mathcal O_I$ が空なら $D_I$ は恒等的に $+1$、
空でなければ $D_I=-1$ の割合は $1/3$ 以上 $2/3$ 以下となる。

**証明。** 各 $p\mid W$ で $v=4u\bmod p$ の禁止値は
$A(v)=G_I(v)=0$ を満たす集合であり、奇数位数の根だけで構成される。
零は常に許される。$p\in\mathcal O_I$ を一つ固定する。禁止集合は $x_p$ を含む。
$v/x_p=w$ とすればこの素数での符号は $(\frac{1-w}{p})$。
$w=1$ を除く全体で正負は各 $(p-1)/2$ 個ある。

* $p\equiv1\bmod4$ なら、奇数位数の部分群の大きさは高々 $(p-1)/4$。
  どちらの符号も除かれるのは高々 $(p-1)/4$ 個。
* $p\equiv3\bmod4$ なら、奇数位数の部分群は大きさ $(p-1)/2$。
  1 以外を逆元と対にすると $1-w^{-1}=-(1-w)/w$ で符号が逆になる。
  禁止集合自体が逆元で閉じる必要はない。各符号で除かれるのは高々 $(p-3)/4$ 個。

従って残る各符号の個数は $(p-1)/4$ 以上 $(p-1)/2$ 以下。
他の素数での有効な剰余をすべて固定しても、中国剰余定理でこの比率が保たれる。これで示せた。

## 4. 重なりを消せば Jacobi 記号一つで十分

**定理 3（スカラー仮定不要）.** $I$ を全導手とし、$u=\Delta v$ とする。
$$
 \boxed{\quad
 \exists v\ge1:\left(\frac{A(4\Delta v)}{G(4\Delta v)}\right)=-1
 \quad\Longleftrightarrow\quad
 \exists p\nmid\Delta:\ v_p(W)\text{ が奇数}.\quad} \tag{3}
$$
右辺が真なら、一周期の有効な $v$ のちょうど半分が負符号である。
同じ結論が単独導手を含む任意の $I$ で、右辺をその導手集合に限定して成立する。

実際 $p\mid\Delta$ では全成分で $B_d\equiv1$。
$p\mid W$ かつ $p\nmid\Delta$ では $R_0/(A,p)$ が一次元なので
該当素イデアルはただ一つ、剰余次数 1、付値は $v_p(W)$。
従って (1) に残るのは (2) のうち単純な素数だけである。
各単純な素数で当該導手を選んだ場合、禁止値は一つだけであり、
それを除くと二次指標は完全に均等。中国剰余定理で結論を得る。
従って (3) の左辺の計算には $E_j$ も $S_I$ も要らない。

## 5. 一周期より短い探索上界

全導手を使う。$D_0=\operatorname{rad}(\Delta)$、
$R=\prod_{p\mid W,\ p\nmid\Delta}p$、
$C=\prod_{p\in\mathcal O,\ p\nmid\Delta}p$ とおく。空積は 1。
次は存在証明であり、検査時にこれらの整数を求める必要はない。

**定理 4.** 定理 1 の仮定の下で $\mathcal O\ne\varnothing$ なら、
$D_I(u)=-1$ となる有効な正整数 $u$ が
$$
 u\le D_0\left(1+
 2^{\omega(R)}\frac{R}{\varphi(R)}
 [1+\sqrt C(1+\log C)]\right)
 =O_\epsilon(W^{1/2+\epsilon})
 \qquad(\epsilon>0) \tag{4}
$$
の範囲に存在する。$C>1$ の場合はスカラー仮定なしで同じ範囲に
$J_I(u)=-1$ があり、$u$ は $D_0$ の倍数に取れる。
ここで $D_0$ と (3) の $\Delta$ の違いは重要である。

**証明。** $u=u_0+D_0j$、$0\le u_0<D_0$ とする。
$C>1$ なら $u_0=0$ とし、§4 と同じく重なりのある素数を全部消す。
$C=1$ なら $\mathcal O$ は $D_0$ の素因数の中にあるから、
§3 の局所計数でその一つで負符号を選び、他のすべてで 0 の剰余を取る。
この場合は $R$ 上の禁止値だけ避ければよい。

各 $p\mid R$ で禁止される $j$ は一つだけ。従って $0\le j<H$ の有効な個数は
包除により $H\varphi(R)/R$ との差が高々 $2^{\omega(R)}$ である。
$C>1$ のとき、有効な $j$ で符号は定数倍を除いて
$\chi_C(j-a)=(\frac{j-a}{C})$。ここで $a$ は $p\mid C$ での禁止値を
中国剰余定理で合わせたもの。$C$ の素因数の禁止値では自動的に零になる。
残る $R/C$ の素因数について包除すれば、有効な $j$ 上の符号和の絶対値は高々
$$
 2^{\omega(R/C)}\sqrt C(1+\log C).
$$
実際、各包除項の公差は $C$ と互いに素なので、定数倍と平行移動で
$\chi_C$ の区間和となる。平方自由な奇数 $C>1$ に対し非零周波数の
離散 Fourier 係数（和で正規化なし）は絶対値高々 $\sqrt C$。
これは素数ごとに、零周波数では 0、非零周波数では二乗絶対値が
$\sum_{r\ne0}\chi_p(r)\sum_{y\ne0}\exp(2\pi i(r-1)y/p)=p$
となることから従う。区間の等比和の絶対値は周波数 $h$ で
$C/(2\min(h,C-h))$ 以下。Fourier 反転で区間和の上界 $\sqrt C(1+\log C)$ を得る。

従って (4) の括弧内の第 2 項を超える最小の整数を $H$ とすれば、
$C>1$ では有効な個数が符号和の絶対値を超え、$C=1$ でも有効な個数は正。
$u=0$ は正符号なので得られる $u$ は正である。
最後に $D_0^2 C\mid W$ で、$2^{\omega(R)}R/\varphi(R)\le 3^{\omega(R)}$
は各 $\delta>0$ について $O_\delta(R^\delta)$
（$p^\delta<3$ となる有限個だけを定数に吸収する）。
これで (4) が従う。$W\le [L(n+1)]^{n-1}$ だが、
この上界を用いた探索は次数に対し多項式時間とはいえない。

## 6. 実際の係数で従来の指標積が全て正になる一成分

$n=25$、$I=\{25\}$ とする。
$R_d(T)=\operatorname{Res}(\Phi_d,A+T)$、$R_*(T)=R_5(T)R_{25}(T)$ とおく。
$R_*(0)=W$、$\gcd(W,R_*'(0))=31$ である。
$R_*'(0)$ は $P$ の余因子の和なので $\Delta\mid31$。
法 31 で相異なる二根 2,4 が消えるから $\Delta=31$。
いずれも位数 5 で、$v_{31}(W)=2$。従って全奇付値素数は単純であり、
導手 25 においては $W$ を割る重なりのある素数の寄与はない。

この導手だけで、従来の全 $a\in(\mathbb Z/25)^\times$ について
$$
 \prod_{p\in\mathcal O_{\{25\}}}\left(\frac{1-x_p^a}{p}\right)=+1.
$$
実際、[前々稿 §3a](https://github.com/porarrirr/yamamura-conjecture/blob/1bcf230427f27463f0dd3a8ba6f47e05c28eda00/research/strategies/odd-square-smith-reciprocity.md)
の絶対符号は $(\frac{L/25}{5})=+1$ である。
ここで $\varphi(25)/2=10$、$\mu(25)=0$、$L/25\equiv1\bmod5$ を使った。

この主張は相互法則とは独立に数値でも確かめられる。
$w=R_{25}(0)$、$Q(T)=\operatorname{Res}(\Phi_{25},A+TX)$ とおく。
$\gcd(w,R_{25}'(0))=1$ なので
$r=Q'(0)/R_{25}'(0)\bmod w$ が取れる。
各 $p\mid w$ で、根にわたる積の微分では唯一の共通根に対応する項だけが残るから
$r\equiv x_p\bmod p$。従って $w$ を因数分解せずに
$(\frac{1-r^a}{w})$ の全 20 個と $(\frac{1-4/r}{w})$ を比較できる。
前者はすべて $+1$、後者は $-1$ である。

実際、新しい検査は $u=1$ で既に
$$
 D_{\{25\}}(1)=J_{\{25\}}(1)
 =\left(\frac{520636878942}{1100586419201}\right)=-1.
$$
従ってこの成分で正の積が続くのは空積だからではない。
また全導手版 (3) では $v=1$、すなわち $t=124$ で負符号が出る。
$t=992$ では逆に両成分の記号がともに負で全体の積は正になる。
これは導手 25 単独の比較である。導手 5 も含めて従来の全検査が通る例ではない。

[検算](../../Yamamura/Research/check_scalar_translate.py) は
Python 3.14.5、SymPy 1.14.0 で `python3 Yamamura/Research/check_scalar_translate.py` を実行する。
範囲は $n=25$、$t=4,124,248,992$ と上記の整数恒等式である。

## 残る問題

負符号が一つ出れば [#796 の同値定理](https://github.com/porarrirr/yamamura-conjecture/blob/4fafec407a57c49a87e9e27fb822d365e5db8242/Yamamura/Research/OddSquareGalois.lean)
によりガロア群は $S_{m^2}$ になる。
しかし $\mathcal O=\varnothing$ のときは $D_I$ は有効な全引数で $+1$ である。
この可能性を実際の調和係数から一様に排除することが必要であり、密度評価はその証明にはならない。
特に (3) の左辺を奇付値の存在を仮定せずに実現できれば、単純な素数だけで十分となる。
