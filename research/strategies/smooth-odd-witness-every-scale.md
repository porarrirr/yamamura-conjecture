# すべての十分大きな区間で、対数を超える個数の奇付値素数を同時に作る

[親 issue #1](https://github.com/porarrirr/yamamura-conjecture/issues/1) の探索段階の目標に対する数学的研究。
[移動する素数の議論 #602](https://github.com/porarrirr/yamamura-conjecture/blob/dff767b51eb144b65893e82736440a35cfb7e480/research/strategies/moving-band-odd-sieve.md)、
[任意個の同時奇付値](https://github.com/porarrirr/yamamura-conjecture/blob/69aac30b1534aa825e31586ada8bef512fd0ea4d/research/strategies/many-full-odd-band-two.md)、
[平行移動の検査 #813](https://github.com/porarrirr/yamamura-conjecture/blob/2a56fb2d6009c76f7ef9dfd00841b09b06ef388e/research/strategies/scalar-translate-reciprocity.md)
を使う。以下は紙上の証明案。主な追加点は、各 $p$ ごとに別の指数を許すことと、
$(p-1)/2$ が一つの最小公倍数を割るよう、同じ重みで素数と除外分を数えることである。

## 1. 結論と量化

対数は自然対数とする。十分大きな実数 $X$ に対し
$$
 Y=\frac{\log X}{\log\log X},\qquad P=Y^{100/99},\qquad
 D=\operatorname{lcm}(1,\ldots,\lfloor Y\rfloor)_{\rm odd}
$$
とおく。末尾の添字は奇数部分を表す。

**定理.** $[X,1.01X]$ 内の長さ $100X/P$ の任意の区間に、
奇数 $m$ の集合と素数の集合 $\mathcal P$ を取れて
$$
 \#\{m\}\ge X^{1-o(1)},\qquad
 \mathcal P\subset[P,2P],\qquad
 |\mathcal P|\gg\frac{P}{(\log P)^2}.
$$
$\mathcal P$ は選んだ $m$ に共通である。さらに
$0\le r\le \lfloor\log X/(\log\log X)^2\rfloor$ を許し、
$\mathcal P$ の任意の $r$ 個を指定してから $m$ の集合を決めてよい。
$n=m^2$、$L=\operatorname{lcm}(1,\ldots,n)$、
$A=LF_n$、$G=F_n'=1+\cdots+T^{n-1}$、$W=\operatorname{Res}(G,A)$ とすると
$$
 v_p(W)=\begin{cases}
 p^2 & p\text{ が指定された場合},\\
 1 & p\in\mathcal P\text{ のその他の場合}.
 \end{cases} \tag{1}
$$
ここで $p\equiv3\bmod8$、$e_p=\lfloor\log_p n\rfloor$ として
$v_p(\operatorname{disc}(F_n))=v_p(W)+v_p(n)-e_p(n-1)$ はいずれも奇数である。
特に **重なりのない素数だけでも $(\log n)^{1.01}$ 個以上** になる。
実際 $100/99>1.01$ で $r=o(P/(\log P)^2)$。

$X=\sqrt{(8/5)2^K}$ と取れば全区間が strict Q3 に入る。
従って各十分大きい二進区間のこの部分に、上記の同時証明を持つ次数がある。
[#796 の同値定理](https://github.com/porarrirr/yamamura-conjecture/blob/4fafec407a57c49a87e9e27fb822d365e5db8242/Yamamura/Research/OddSquareGalois.lean)
からそれらのガロア群は $S_n$。これは指定されたすべての $m$ についての主張ではない。
特に構成では $D\mid m$ とするため、大きな素数 $m$ には適用できない。

## 2. 共通の最小公倍数に入る素数を数える

$K_0=\log(X^2/(5/2))$ とおく。必要なのは
$$
 \#\left\{P<p\le2P:\ p\equiv3\bmod8,\ (p-1)/2\mid D,\quad
 \left\|\frac{K_0}{\log p}\right\|<\frac{1}{100\log P}\right\}
 \gg\frac{P}{(\log P)^2} . \tag{2}
$$
$\|\cdot\|$ は最寄りの整数までの距離。$K_0\asymp P^{99/100}\log P$。
(2) では一つの短区間での素数分布を仮定しない。以下の §§2–4 で証明する。

$0\le\psi\le1$ を $(-1/100,1/100)$ に台を持つ固定の非零の滑らかな関数とし
$$
 w(v)=\sum_{j\in\mathbb Z}\psi((v-j)\log P),\quad
 b=\int_0^1w(v)\,dv=\frac{\int\psi}{\log P},\quad
 F(x)=K_0/\log x .
$$
重みは $w(F(x))$。Fourier 係数は任意の固定 $B$ について
$\ll_B (\log P)^{-1}(1+|h|/\log P)^{-B}$ である。
従って絶対値和は $O(1)$ で、$H=P^{1/200}$ までで打ち切る一様誤差は
$B$ を十分大きくすれば $O(P^{-3})$。以下 $\mathrm e(v)=\exp(2\pi i v)$。

**必要な二つの評価** は次の通り。
$$
 \sum_{\substack{P<p\le2P\\p\equiv3\bmod8}} w(F(p))
     =(1/4+o(1))\,bP/\log P, \tag{3}
$$
$$
 \sum_{\substack{P<j\le2P\\j\equiv a\bmod d}} w(F(j))
     = bP/d+O(P^{0.52}) \quad(d\ge1). \tag{4}
$$
(4) の和は素数でなく整数を走る。誤差は $a,d$ に一様である。

## 3. 振動和の評価

使用する解析的入力は[固定法の算術級数の素数定理](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf)
と [van der Corput の二階微分評価](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf)
である。後者は長さ $M$ の区間上で $|f''|\asymp\lambda>0$ なら
$\sum \mathrm e(f(j))\ll M\sqrt\lambda+1/\sqrt\lambda$ という形を使う。

$1\le |h|\le H$、$T=|h|K_0/(\log P)^2$ と置くと十分大きい $P$ で
$P^{0.98}\le T\le P^{0.995}$。区間 $[P,2P]$ 上で
$$
 hF''(x)=\frac{hK_0}{x^2}\left(\frac{1}{\log^2 x}+\frac{2}{\log^3 x}\right).
$$
法 $d$ の級数上の任意の部分区間で、非零周波数の和は
$\ll\sqrt T+P/(d\sqrt T)$。$d>P$ なら自明な個数評価でよい。
これと周波数 0 の項で (4) を得る。

(3) に対し、$P<j\le P'\le2P,\ j\equiv3\bmod8$ 上で
$\sum \Lambda(j)\mathrm e(hF(j))\ll P^{1-\eta}$ をある固定 $\eta>0$ で示す。
$\Lambda$ は von Mangoldt 関数。$U=V=P^{1/8}$ とし、添字で関数の台を制限する。
Dirichlet 畳み込みの恒等式
$$
 \Lambda=\mu_{\le U}*\log+\Lambda_{\le V}
 -\mu_{\le U}*1*\Lambda_{\le V}+\mu_{>U}*1*\Lambda_{>V}
$$
を使う。これは $\log=1*\Lambda$ と $\mu*1$ が単位元であることから従う。
第 2 項は消える。第 1, 3 項では小さい変数をまとめて $a\le P^{1/4}$ とする。
係数の絶対値は高々 $1+\log P$。内側は法 $8a$ の級数であり、
必要なら部分和分を用いて、合計は
$$
 \ll (\log P)^3(P^{1/4}\sqrt T+P/\sqrt T).
$$

第 4 項では $\mu_{>U}$ と $1*\Lambda_{>V}$ に分ける。両変数とも $P^{1/8}$ より大きく、
各係数は $O(\log P)$。法 8 の各変数の剰余類を固定し、二進分割して
$m\asymp M,\ l\asymp B_0$、$M\ge B_0,\ MB_0\asymp P$ とする。
剰余条件は係数に含める。$m$ 側で Cauchy–Schwarz を用いて平方を展開すると
$l\ne l'$ の内側の位相は $h(F(ml)-F(ml'))$ となる。
積条件は $m$ に対する一つの区間を与える。
この位相の $m$ による二階微分の絶対値は
$$
 \asymp \frac{T}{M^2\log P}\frac{|l-l'|}{B_0}.
$$
実際 $m^{-2}hK_0$ を括った後で $v^{-2}+2v^{-3}$ を
$v=\log(ml)$ と $v'=\log(ml')$ で差し引くため、$\log P$ を一つ余分に失う。
$q=|l-l'|$ ごとに二階微分評価を使い、$q^{-1/2}$ を和すればよい。
$l=l'$ の対角部分は $O(M^2B_0(\log P)^4)$ となる。非対角での内側の和の上界は
$$
 \ll \sqrt{\frac{Tq}{B_0\log P}}+
 M\sqrt{\frac{B_0\log P}{Tq}}.
$$
各 $q$ に高々 $2B_0$ 組あるため、各二進区間の和の二乗を $(MB_0)^2$ で割った値は
$$
 \ll (\log P)^4\left(B_0^{-1}+
 \frac{\sqrt{T/\log P}}{M}+\sqrt{\frac{\log P}{T}}\right).
$$
$M\gg\sqrt P$ なので第 2 項も $O(P^{-1/400})$ である。全区間を合計しても例えば
$\eta=1/2000$ が取れる。素数冪のうち指数 2 以上の項を除き、
部分和分と Fourier 展開を使うと、周波数 0 の素数定理の主項だけが残り (3) となる。

## 4. 大きい素因数の除去と定数

まず $p-1$ が $Y$ より大きい、指数 2 以上の素数冪で割れる場合をすべて除く。
$[1,2P]$ のこのような整数の個数は
$\ll P Y^{-1/2}\log P$。実際 $[Q,2Q]$ 内の真の冪は
$O(\sqrt Q\log Q)$ 個で、各冪の倍数を数え $Q\ge Y$ を二進的に和せばよい。
これは $o(bP/\log P)$。

次に素数 $r>Y$ に対し $p=ar+1$ となるものを除く。
$a\le 2P^{1/100}$ で、$p\equiv3\bmod8$ なら $a\equiv2\bmod4$。
このとき $r$ の剰余類も法 4 で一つに決まる。
以下では **$a$ の法 8 の剰余を一つに限定せず**、この法 4 の条件を使う。

$z=P^{1/5}$ とする。$a$ を固定し、$P<ar+1\le2P$ と上の法 4 条件を満たす整数 $r$
に重み $w(F(ar+1))$ を与える。奇数平方自由な $d$ について
$d\mid r(ar+1)$ となる重みの和は、(4) と中国剰余定理により
$$
 \frac{bP}{4a}f(d)+O(\rho(d)P^{0.52}),\quad
 f(d)=\rho(d)/d,\qquad
 \rho(\ell)=\begin{cases}1&\ell\mid a,\\2&\ell\nmid a\end{cases}
$$
となる。$\ell$ は奇素数で $\rho$ は乗法的。実際 $r$ の法 $4d$ の各剰余類は
$ar+1$ の法 $4ad$ の級数となる。

奇数平方自由な $d\le z$ を添字とし、$g(\ell)=f(\ell)/(1-f(\ell))$ を乗法的に拡張する。
$G_a(z)=\sum_{d\le z}g(d)$ と置く（この節の篩の和は奇数平方自由な指数のみ）。
実数 $\lambda_1=1$、その他の $\lambda_d$ を選ぶ。
$r,ar+1$ がともに $z$ より大きい素数なら
$(\sum_{d\mid r(ar+1),\ d\le z}\lambda_d)^2=1$。
従ってこの平方の重み付き和が上界となる。主項の二次形式は
$$
 \sum_{d,e}\lambda_d\lambda_e f([d,e])
 =\sum_{s\le z}\frac1{g(s)}
       \left(\sum_{s\mid d}\lambda_d f(d)\right)^2 .
$$
これは $1/f((d,e))=\sum_{s\mid(d,e)}1/g(s)$ による。
内側を $\mu(s)g(s)/G_a(z)$ に指定すると、倍数上の Möbius 反転で
$\lambda_1=1$、二次形式の値は $1/G_a(z)$ となる。さらに
$$
 |\lambda_d|\le\frac{g(d)}{f(d)}
 =\prod_{\ell\mid d}(1-f(\ell))^{-1}\le3^{\omega(d)} .
$$
実際、
$$
 \lambda_d f(d)
 =\sum_{d\mid s}\mu(s/d)\mu(s)g(s)/G_a(z)
 =\frac{\mu(d)g(d)}{G_a(z)}
   \sum_{k\le z/d,\ (k,d)=1}g(k)
$$
であり、最後の和は $G_a(z)$ 以下。
したがって誤差の総和は $a$ 一つにつき $O(P^{0.52}z^{2+o(1)})$。
ここでは固定 $c$ について $c^{\omega(d)}=d^{o(1)}$ を使った。
$a$ 全体でも $O(P^{0.93+o(1)})$ である。

**分母の下限。** 全奇素数で局所因子を $2/(\ell-2)$ とした和を $G_*(z)$ とする。
$\ell\mid a$ での因子の損失は、
$\ell$ を含む残りの和が $\ell$ を含まない和以下（局所因子を除いて比較）なので
$$
 G_a(z)\ge G_*(z)/B(a),\qquad
 B(a)=\prod_{\ell\mid a,\ \ell>2}\left(1+\frac1{\ell-2}\right).
$$
実際、局所因子を変えるときの比の上限は
$(1+2/(\ell-2))/(1+1/(\ell-1))=(\ell-1)/(\ell-2)$。
また
$$
 \sum_{j\ge1}\frac{j+1}{\ell^j}
 =\left(\frac{\ell}{\ell-1}\right)^2-1\le\frac{2}{\ell-2}.
$$
従って奇数を素因数の集合ごとにまとめると
$$
 G_*(z)\ge\sum_{\substack{uv\le z\\u,v\ \mathrm{odd}}}\frac1{uv}
 =\frac18(\log z)^2+O(\log z).
$$
最後の式は $\sum_{v\le t,\ v\ {\rm odd}}1/v=(\log t)/2+O(1)$ を二度使えばよい。

$A_0=2P^{1/100}$ として、$B(a)$ を奇数の約数で展開すると
$$
 \sum_{\substack{a\le A_0\\a\equiv2\bmod4}}\frac{B(a)}{a}
 \le\left(\tfrac14\log A_0+O(1)\right)
 \prod_{\ell>2}\left(1+\frac{1}{\ell(\ell-2)}\right)
 \le e^{1/2}\left(\tfrac14\log A_0+O(1)\right).
$$
最後は $1/(j(j-2))$ の奇数 $j\ge3$ 全体での和が $1/2$ であることによる。
これらを合わせると除外する $p=ar+1$ の重みは高々
$$
 \sum_{a\equiv2\bmod4,\ a\le A_0}\frac{bP}{4aG_a(z)}
 +o(bP/\log P)
 \le \left(\frac{e^{1/2}}{8}+o(1)\right)\frac{bP}{\log P}.
$$
実際、係数は $(8/4)\cdot 5^2\cdot(1/4)\cdot(1/100)\cdot e^{1/2}$。
$e^{1/2}/8<1/4$ なので (3) の主項は正の割合で残る。
残った $p$ では $p-1$ の各素数冪因子が $Y$ 以下、かつ $v_2(p-1)=1$ である。
これで (2) が示された。

## 5. 微分恒等式と一つの共通区間

(2) の各 $p$ に対し $K_0/\log p$ に最も近い整数を $e$ とする。
$|K_0-e\log p|\le\log(2P)/(100\log P)$ より、全 $X\le m\le1.01X$ で
$2<m^2/p^e<3$、かつ $e\ge 3$ である。
$p\equiv3\bmod8$ なので $-2$ は平方剰余であり、位数は $(p-1)/2$ を割る。
従って $D\mid m$ なら $(-2)^n=1\bmod p$。

まず $p\nmid m$ とする。$C=p^eF_n$ と書くと
$$
 C(T)\equiv (T+T^2/2)^{p^e}\pmod p,\qquad
 (1-T)C'(T)=p^e(1-T^n).
$$
従って非自明な $n$ 乗根のうち法 $p$ で消えるのは $-2$ の持ち上げ $\zeta$ 一つ。
しかも $C'(\zeta)=0$ なので $C(\zeta)\equiv C(-2)\pmod{p^2}$。
ここでは $C$ の係数が $p$ 進整数であることを使う。$-2$ 自体が標数零で
$n$ 乗根である必要はない。

$t=\lfloor n/p^{e-1}\rfloor-2p$、$y=(-2)^p\bmod p^2$ とおく。
$y^p=y\bmod p^2$ である。分母の付値 $e,e-1$ の項だけを残すと
$$
 C(-2)/p\equiv
 B_p(t):=\frac{y+y^2/2}{p}
 +\sum_{\substack{1\le j\le2p+t\\p\nmid j}}\frac{(-2)^j}{j}
 \pmod p .
$$
第 1 項は法 $p^2$ の値を $p$ で割るという意味である。
特に $B_p(t+1)-B_p(t)=4(-2)^{t+1}/(t+1)\ne0$（$0\le t<p-1$）。
**連続二桁の両方が不良となることはない。**

$p\mid m,\ p^2\nmid m$ の場合、法 $p$ で同じ $-2$ に落ちる根が
$p^2$ 個ある。各根は $\zeta\xi$ と書け、$\xi^{p^2}=1$、
$\zeta$ は先と同じ $-2$ の Teichmüller 持ち上げである。
法 $p^2$ に寄与する項は指数が $p^{e-1}$ の倍数なので $\xi$ は消え、
$C(\zeta\xi)\equiv C(\zeta)\equiv C(-2)\pmod {p^2}$。
他の根はすべて単元値である。よっていずれの場合も $B_p(t)\ne0$ なら
$L/p^e$ は単元ゆえ (1) が成立する。

**同じ根に対する選択。** 長さ $100X/P$ の指定区間を $10000$ 等分する。
$m$ を一時的に実変数とし、各 $p$ で $m^2/p^{e-1}-2p$ の導関数は
$3P/X$ 以上 $12P/X$ 以下である。よって区間内には完全な桁区間
（この関数が一つの整数から次の整数まで動く区間）が少なくとも 298 個ある。
少なくとも 149 個は良い桁であり、一つの完全な桁区間は長さが $X/(12P)$ 以上なので、
内部に少なくとも 1 個の等分区間を完全に含む。
二重計数により、ある等分区間 $J$ は (2) の候補の少なくとも $149/10000$ に対し
全体が良い桁に入る。それらを $\mathcal P$ とする。
この段階ではまだ $m$ を一つも選んでいない。

任意の指定集合 $S\subset\mathcal P$、$|S|=r$ に対し
$M=D\prod_{p\in S}p$ とする。素数定理から
$$
 \log M\ll Y+r\log(2P)\ll\log X/\log\log X .
$$
$J$ で $m=Ml$、$l$ は奇数とすると候補は $|J|/(2M)+O(1)=X^{1-o(1)}$ 個。
$\mathcal P$ のどの素数も $D$ を割らず、
$\sum_{p\in\mathcal P}1/p\ll1/\log P$ だから、$l$ がそのいずれかで割れるものを
除いても候補の $1-o(1)$ が残る（端数誤差は $O(P)$）。これで定理を得る。

## 6. 平行移動での具体的な負符号

$P_A$ を $\prod_{1<d\mid n}\mathbb Z[\zeta_d]$ 上の $A$ 倍の行列、
$\Delta$ をその余因子の最大公約数とする。
$p\in\mathcal P\setminus S$ なら $v_p(W)=1$ より $p\nmid\Delta$。
従って [#813 の定理 3](https://github.com/porarrirr/yamamura-conjecture/blob/2a56fb2d6009c76f7ef9dfd00841b09b06ef388e/research/strategies/scalar-translate-reciprocity.md)
の十分条件が、奇付値の存在を仮定せずに上の各 $m$ で成立する。

さらに $Q=W/p$ とし、$1\le b<p$ を $\Delta Q b\equiv-1\bmod p$ と取る。
$v=Qb$、$t=4\Delta v$ なら
$$
 \left(\frac{A(t)}{G(t)}\right)=-1 .
$$
実際、$W$ を割る他のどの素数でも $t=0$ が剰余での値なので、
#813 の積公式 (1) で $1-t/\zeta$ の寄与はすべて 1。
$p$ では根 $-2$ の一つだけが深さ 1 であり、$t\equiv-4$ だから
$1-t/(-2)\equiv-1$ は非平方。すべての局所値が非零で検査は有効である。
これは存在の明示式で、$W$ を実際に計算する必要はない。
指定した $p\in S$ については余核の $p$ 部分の次元が $p^2$ なので $p\mid\Delta$。
このような重なりによる奇付値も同時に生成できる。実際、該当する全局所成分で $A$ は $p$ の単元倍なので、余核の $p$ 部分は $p$ で消え、その位数は $p^{p^2}$ である。

## 7. 検証範囲

[Lean の補題](../../Yamamura/Research/SmoothOddWitness.lean) は
二次形式の対角化、局所因子の二つの恒等式・不等式、共通区間の二重計数を確認する。
素数の分布、篩の適用、局所数論、漸近的結論は紙上の議論である。

[整数検算](../../Yamamura/Research/check_smooth_odd_witness.py) は
Python 3.14.5 の標準ライブラリだけで
`python3 Yamamura/Research/check_smooth_odd_witness.py` を実行する。
単一例として $K=4096$、$N=13\cdot2^{K-3}$、$D$ を 1200 以下の最小公倍数の奇数部分とし、
$60000<p<120000$ の $p\equiv3\bmod8$ を全走査して $(p-1)/2\mid D$ かつ
$N$ で先頭桁 2 のものを選ぶ。これは漸近定理のパラメータを有限の範囲に代入した主張ではない。
27 個中小さい 5 個を指定し、$M$ を上と同様に作り、
$\lfloor\sqrt N/M\rfloor$ の最下位ビットを 1 にした数を $l$ として $m=Ml$ とする。
実際の $m^2$ で全 27 個の桁と $p$ 進条件が成立する。
第 2 桁は有限対数の二項恒等式と分母別の直接和で照合した。
巨大な $W$ の直接計算は行っていない。各付値の結論は §5 の補題による。

## 未解決点

以上は根の区間を先に指定し、その中で $m$ を選ぶ定理である。
個々の $m$ が与えられたとき、$(p-1)/2\mid m$ を課せる保証はない。
特に素数 $m$ で $p<m$ なら $1<\operatorname{ord}_p(-2)<m$ は $m^2$ を割れない。
この場合には同じ先頭 2 の接触による証明を期待できない。
次の課題はこの整除条件を要しない単純な素数の存在、または単純な素数を要しない
判別式の非平方証明である。全奇平方次数に対する予想は未解決である。
