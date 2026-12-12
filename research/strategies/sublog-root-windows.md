# 任意の正の対数冪幅で、奇平方次数の判別式の平方類を分離する

[親 issue #1](https://github.com/porarrirr/yamamura-conjecture/issues/1) の target に対する数学的研究。
[前稿 #823](https://github.com/porarrirr/yamamura-conjecture/blob/1444e8f7a1f334f9621c7492cf23af0e4f2b997e/research/strategies/smooth-odd-witness-every-scale.md)
では $m$ に大きな最小公倍数を要求した。以下は $m$ の事前の整除条件を外す紙上の証明案。
有限和の部分を Lean で、別に具体的な素数を含む区間を整数演算で検証した。

## 1. 結論

$F_n=1+\sum_{j=1}^n Z^j/j$、$D(m)=\operatorname{disc}(F_{m^2})$ とする。
$0<\epsilon\le 1$ を固定し、十分大きな実数 $X$ に対し
$$
 H=\lfloor(\log X)^\epsilon\rfloor,\qquad P=H^{1/3}.
$$
$[X,1.01X]$ に入る長さ $H$ の等差数列 $m_j=m_0+2aj$（$0\le j<H$、$m_0$ は奇数、$a$ は正整数）を考える。
$a=1$ を含め、$a$ の $(1,P]$ 内の異なる素因数の個数が $H^c$ 以下の場合を扱う。
ここで長さは項数を表す。

**定理.** ある $c=c(\epsilon)>0$ が存在し、上の条件を満たすすべての数列に対して次が成り立つ。
評価は許されたすべての数列と任意の $b\in\mathbb Q^\times$ に一様である。
$$
 \#\{j:D(m_j)/b\in\mathbb Q^{\times2}\}\ll_\epsilon H^{1-c}. \tag{1}
$$
さらに高々 $O_\epsilon(H^{1-c})$ 項を除き、
$D(m_j)/b$ が $\mathbb Q_p$ で非平方になる素数 $P<p\le 2P$ は
$\gg_\epsilon P/(\log P)^3$ 個ある。例外集合は $b$ に依存してよい。各 $p$ では
$D(m_j)$ の平方因子を除いた値が単元であることも要求できる。

* $b=1$ なら、各区間の全項のうち $1-O_\epsilon(H^{-c})$ の割合でガロア群は $S_{m_j^2}$。
  [#796 の galois_iff_units](https://github.com/porarrirr/yamamura-conjecture/blob/4fafec407a57c49a87e9e27fb822d365e5db8242/Yamamura/Research/OddSquareReduction.lean)
  を使った。$\epsilon>1$ の通常の区間も $\epsilon=1$ の区間に分割できる。
* どの平方類も (1) を満たすから、区間内には $\gg H^c$ 種類の平方類があり、
  それらが張る $\mathbb F_2$ 空間の次元は $c\log_2 H-O_\epsilon(1)$ 以上。
  また、任意の $s$ 個の素数以外で付値がすべて偶数となる項は $\ll_\epsilon 2^s H^{1-c}$ 個。
  実際 $D(m)>0$ で、該当する平方類は高々 $2^s$ 個である。
* 例えば任意の十分大きな**指定素数** $q$ に対して、$t$ を $[T,1.005T]$ の奇数、
  $T=\lceil 1000(\log q)^\epsilon\rceil$ とすると、$m=qt$ のうち
  $1-O_\epsilon(T^{-c})$ の割合で非平方となる。$X=qT,\ a=q$ で、
  最後の端数は長さ $H$ の区間を重ねて覆う。$t=1$ への降下は示していない。

特に strict Q3 の任意の点の片側に同じ四分位内でこの幅を確保できる。
素数だけに母集団を制限した短区間の割合や、区間の始点そのものは保証しない。

## 2. 実際の係数から得る局所判定

$n=m^2$、$G_n=1+Z+\cdots+Z^{n-1}$ とする。$F_n'=G_n$ と $n\equiv1\pmod4$ から
$$
 D(m)=n\,p^{-e(n-1)}\operatorname{Res}(G_n,p^eF_n).
$$
$2p^e<n<3p^e$、$p>3$、$e\ge1$ とすると右辺の外の因子は平方で、
$p^eF_n\equiv Z^{p^e}(1+Z^{p^e}/2)\pmod p$。
$G_n$ はモニックで偶数次なので終結式は法 $p$ で
$2^{-(n-1)}G_n(-2)$ になる。これは乗法性と Frobenius による公式で、$p\mid m$ も許す。
$D(m)>0$ は非実根の共役対における積と
[#796 の分離性](https://github.com/porarrirr/yamamura-conjecture/blob/4fafec407a57c49a87e9e27fb822d365e5db8242/Yamamura/Research/OddSquareGalois.lean)
から従う。

$p\equiv3\pmod8$ とし、$x=-2\in\mathbb F_p^\times$、$d=\operatorname{ord}_p(x)$ と置く。
$(-2/p)=1$ なので $d\mid(p-1)/2$ は奇数。$\chi_p$ を零で 0 とした二次指標とすると
$$
 f_p(t)=\chi_p(3(1-x^t)),\qquad
 \chi_p(G_n(-2))=f_p(m^2). \tag{2}
$$
従って非零符号が $b$ の $p$ 進単元部分の符号と異なれば $D(m)/b$ は局所非平方。
$v_p(b)$ が奇数なら非零符号のどちらでもよい。零は常に保留する。

## 3. 全項を同じ先頭桁にする素数

$K=\log(X^2/(5/2))$、$F(y)=K/\log y$ とし、$0\le\psi\le1$ は
$(-1/100,1/100)$ に台を持つ固定の非零の滑らかな関数とする。
$$
 w(u)=\sum_{j\in\mathbb Z}\psi((u-j)\log P),\qquad
 \beta=\int_0^1 w(u)\,du\asymp1/\log P,\qquad W(y)=w(F(y)).
$$
$P<p\le2P$ で $W(p)>0$ なら、最寄りの整数 $e$ に対し
$|K-e\log p|<0.02$ となり、全 $X\le m\le1.01X$ で $2p^e<m^2<3p^e$。

**分布補題.** ある固定の $0<\nu<1/20$ が存在し、次の両式が成り立つ。
和の範囲は $(P,2P]$、$y$ は整数、$p$ は素数、$A>0$ は任意の固定定数。
$$
 \sum_{y\equiv a\ (r)}W(y)=\beta P/r+O(P^{1-\nu}/r)
 \quad(1\le r\le P^{4/5}), \tag{3}
$$
$$
 \sum_{r\le P^\nu}\max_{(a,r)=1}
 \left|\sum_{p\equiv a\ (r)} W(p)\log p-\frac{\beta P}{\varphi(r)}\right|
 \ll_{A,\epsilon} P/(\log P)^A. \tag{4}
$$

証明に使う微分評価を確認する。固定の $k\ge2,\ 0<\eta<1/2$ に対し、
長さ $O(N)$ の区間上 $|g^{(k)}|\asymp U/N^k$、
$N^\eta\le U\le N^{k-\eta}$ なら
$\sum \exp(2\pi i g(l))\ll N^{1-\rho}$ がある $\rho>0$ で任意の部分区間上成り立つ。
$k=2$ は [Graham–Kolesnik, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf)。
帰納段階で $U=N^u$ とし、$v$ を $1-u/2$ と $\eta/4$ の大きい方とする。
$R=\lfloor N^v\rfloor$ として差分不等式
$$
 |S|^2\ll N^2/R+(N/R)\sum_{h=1}^R|S_h|
$$
を使う。これは区間外を零として $R$ 個の平行移動の和に Cauchy–Schwarz を使い展開すればよい。
$S_h$ は重なった区間での位相 $g(l+h)-g(l)$ の和。
$h<RN^{-\eta/8}$ は自明に評価し、残りは平均値の定理より次数 $k-1$ のパラメータが
$Uh/N$ で、$N^{\eta/4}\le Uh/N\le N^{k-1-\eta/4}$。これで帰納法が閉じる。

$w$ の Fourier 係数は任意の固定 $B$ に対して
$\ll_B(1+|h|/\log P)^{-B}/\log P$。絶対値和は $O(1)$、$|h|>P$ の尾は $O(P^{-4})$。
$1\le|h|\le P$ なら $T=|h|K/(\log P)^2$ は
$P^{5/2}\le T\le P^{3/\epsilon+1}$ を満たす。
固定した $k>10(3/\epsilon+3)$ について
$$
 (hF)^{(k)}(y)=(-1)^k hK y^{-k} Q_k(\log y),\quad
 Q_1(v)=v^{-2},\quad Q_{k+1}=kQ_k-Q_k'.
$$
従って $Q_k(v)\asymp v^{-2}$、$-Q_k'(v)\asymp v^{-3}$。
$y=a+rl$ で $N=P/r\ge P^{1/5}$ とすれば $U=T$ で微分評価が使える。
零周波数の端数も含めて (3) を得る。

(4) の零周波数には [Bombieri–Vinogradov の定理](https://kskedlaya.org/ant/chap-bombieri.html)
を両端で使う。各法で素数冪の除去は $O(P^{1/2}\log^2 P)$ で済む。
非零周波数には任意の実数 $\alpha$ に一様な
$$
 \sum_{P<y\le2P}\Lambda(y)\exp(2\pi i(hF(y)+\alpha y))\ll P^{1-\sigma}
 \tag{5}
$$
を示せばよい。剰余条件は加法指標の平均で挿入し、最後に $\nu<\sigma/2$ に縮める。

$U_0=P^{1/8}$ とし、添字でこの値以下か超過かを示すと
$$
 \Lambda=\mu_{\le}*\log+\Lambda_{\le}
 -\mu_{\le}*1*\Lambda_{\le}+\mu_{>}*(1*\Lambda_{>}).
$$
これは $1*\Lambda=\log$ と $\mu*1$ が畳み込みの単位元であることによる。
第2項は消える。第1、第3項では小変数を $a\le P^{1/4}$ にまとめる。
係数は $O(1+\log P)$、内側の変数は $N=P/a$、$k$ 階微分では線形項が消える。
部分和分で対数を除き、(3) と同じ評価を足せば冪節約が得られる。

最後の項では両変数が $U_0$ を超え、係数は $O(\log P)$。
二進分割で $m\asymp M,\ l\asymp L,\ M\ge L,\ ML\asymp P$ とする。
$m$ で Cauchy–Schwarz を使い、内側の平方を展開する。
$l\ne l'$ では $h(F(ml)-F(ml'))+\alpha m(l-l')$ の $m$ に関する $k$ 階微分の絶対値は
$$
 \asymp M^{-k}\frac{T|l-l'|}{L\log P}
$$
である。これは上の $Q_k'$ の評価から従う。従って $M\gg P^{1/2}$ と $L\ll P^{1/2}$ から
微分評価が使える。積の範囲の共通部分は一つの区間である。各ブロックの和の平方は
$\ll (\log P)^4 M(LM+L^2M^{1-\rho})$。対角項も $L\gg P^{1/8}$ で冪節約を持つ。
これで (5) と分布補題が示された。

## 4. 周期の小素因数と平方根近くの位数を除く

以下で $z=P^\theta$、$\theta>0$ は十分小さい固定数。
求める素数の集合 $\mathcal P$ は次をすべて満たすものとする。
$$
 P<p\le2P,\quad W(p)>0,\quad p\equiv3\pmod8,\quad
 \ell\mid (p-1)/2\Rightarrow \ell>z\ \ (\ell\text{ は素数}),\quad
 d=\operatorname{ord}_p(-2)>P^{1/2}(\log P)^8.
$$
**主張.** $|\mathcal P|\gg_\epsilon P/(\log P)^3$。

必要な篩の上下界を導く。奇素数 $\ell\le z$ ごとに禁止事象を一つ置き、
平方自由な $r$ について全 $\ell\mid r$ で禁止事象が起きる重みの和を
$Y\prod_{\ell\mid r}g(\ell)+E_r$ とする。ここで
$g(\ell)$ は $1/(\ell-1),1/\ell,2/\ell$ のいずれかを一貫して使う。
素数を $z^{2^{-j-1}}<\ell\le z^{2^{-j}}$ の空でない組に分ける。
各組の $\sum g(\ell)$ は一様有界で、$V_j=\prod(1-g(\ell))$ は正の定数以上。
これは素数定理の部分和分（(4) の零周波数で用いた定理の法 1 の場合）から従う。

第 $j$ 組の禁止事象が一つも起きない指示関数を $I_j$ とする。
包除を $k_j=2(j+C)$ 次、$k_j-1$ 次で止めた値をそれぞれ $U_j,L_j$ とすると
$0\le I_j\le U_j,\ L_j\le I_j$。積の差を展開して
$$
 \prod U_j-\sum_i (U_i-L_i)\prod_{j\ne i}U_j
 \le \prod I_j\le\prod U_j .
$$
独立な確率 $g(\ell)$ を入れた主項では $U_j-L_j$ の平均は
$\le C_0^{k_j}/k_j!$（$C_0$ は各組の確率和の上界）。
$C$ を固定して十分大きくすればこれを $V_j$ で割った総和は $1/4$ 以下。
よって両側の主項は $Y\prod_j V_j$ の正の定数倍の間にある。
展開に現れる $r$ は $r\le z^{C_1}$、$C_1=\sum_{j\ge0} k_j2^{-j}$。
各係数の絶対値は $O(1+\log\log P)$ 以下なので、誤差は
$O((1+\log\log P)\sum_{r\le z^{C_1}}|E_r|)$ で済む。
以下 $C_1\theta<\nu/4$ とする。積は最初の二種類で $\asymp1/\log P$、
最後で $\asymp1/(\log P)^2$。これも同じ素数定理から得る。

まず $p\equiv3\pmod8$ の素数に重み $W(p)\log p$ を付け、$\ell\mid p-1$ を禁ずる。
法 $8r$ の既約剰余類一つなので (4) により
$Y=\beta P/4,\ g(\ell)=1/(\ell-1)$ で上の誤差は任意の対数冪だけ小さくできる。
従って位数の条件を課す前の $W(p)$ の総和は $\gg\beta P/(\log P)^2$。

次に $d<P^{1/2}/(\log P)^4$ の素数は
$\prod_{j\le P^{1/2}/(\log P)^4}|(-2)^j-1|$ の素因数なので
$O(P/(\log P)^9)$ 個である。残る除外範囲は
$$
 P^{1/2}/(\log P)^4\le d\le P^{1/2}(\log P)^8.
$$
この範囲の $d$ で奇素数 $\ell\le z$ による割り切れがないものについて
$\sum_d 1/d\ll_\epsilon (\log\log P)/\log P$。
実際、二進区間は $O(\log\log P)$ 個、各 $(D,2D]$ には
$g(\ell)=1/\ell,\ Y=D,\ E_r=O(1)$ の上界篩で $O(D/\log P)$ 個しかない。

そのような $d$ ごとに $p=du+1$ と書く。整数 $u$ に重み $W(du+1)$ を付け、
$\ell\mid u(du+1)$ を禁ずる。これはすべての候補を残し、各 $\ell$ で異なる二剰余類を除く。
法 $r$ の各剰余類は $du+1$ の法 $dr$ の一剰余類に対応する。
$dr\le P^{4/5}$ なので (3) により
$$
 Y=\beta P/d,\quad g(\ell)=2/\ell,\quad
 |E_r|\ll 2^{\omega(r)} P^{1-\nu}/(dr).
$$
$2^{\omega(r)}\le r$ だけでも総誤差は十分小さい。
上界篩で重みの和は $\ll\beta P/(d(\log P)^2)$。
$d$ で合計すると $o(\beta P/(\log P)^2)$ となり、主張が従う。
ここでは $p-1$ の大素因数の分布や原始根予想を仮定しない。

## 5. 平方指数による偏り

各 $p\in\mathcal P$ について (2) の符号は $s\bmod d$ を一周させると
$$
 \frac1d\#\{s:f_p(s^2)=\pm1\}=\frac12+o_\epsilon(1) \tag{6}
$$
を各符号で一様に満たす。$d$ の素因数の個数は重複込みで $\le1/\theta$、
非単元の割合は $O_\epsilon(1/z)$。単元の二乗写像の各ファイバーの大きさは
$\le 2^{1/\theta}$ である。実際、奇素数冪ごとに高々二つである。

$R=\lfloor(\log P)^2\rfloor$、$A(t)=R^{-1}\sum_{a=1}^R f_p(a^2t)$ とする。
$a$ はすべて法 $d$ で可逆なので $f_p(s^2)$ の単元上の平均は $A(s^2)$ のそれに等しい。
一方
$$
 \frac1d\sum_{t\bmod d} A(t)^2
 \ll \frac1R+\frac{R^2\sqrt p}{d}=o(1). \tag{7}
$$
実際、$J=(p-1)/d$ とすると $y\mapsto y^J$ は $\mathbb F_p^\times$ から
$\langle x\rangle$ への等重複の全射である。$1\le a<b\le R$ の相関は
$$
 \frac1{p-1}\sum_{y\in\mathbb F_p^\times}
 \chi_p((1-y^{Ja^2})(1-y^{Jb^2})).
$$
両因子は分離的で、後者の根のうち前者の根でないものが存在する。
従って定数倍を許しても平方でない。
[Weil の乗法指標和評価](https://www.sciencedirect.com/science/article/pii/S1071579708000816/pdf#page=3)
を適用し、$y=0$ を除くと $O(JR^2/\sqrt p)$ となる。対角は高々 1 で (7) を得る。
Cauchy–Schwarz とファイバー上界により単元上の平均は $o_\epsilon(1)$。
単元では $d\nmid s^2$ なので零はなく、(6) が従う。

## 6. 短い区間での同時成立の上界

$c=\theta/6$ とする。各 $p$ の周期 $d_p$ は $P$ 以下の奇数である。
まず $(a,d_p)>1$ となる $p$ を除く。共通素因数 $\ell$ は $z<\ell\le P$ を満たし、
$p\equiv1\pmod\ell$。従って除外数は $O(H^cP^{1-\theta})=O(P^{1-\theta/2})=o(|\mathcal P|)$。
残った個数を $N$ とする。
$d_p$ と共通素因数を持つ $d_{p'}$ の個数は $O_\epsilon(P^{1-\theta})$。
実際 $d_p$ の各素因数 $\ell>z$ に対して $p'\equiv1\pmod\ell$ を数えればよい。
従って $r=\lfloor P^{\theta/2}\rfloor$ 個ずつ、組内で周期が互いに素になるように
貪欲に取り出せる。残りが $N/2$ 未満になったら止める。一組を完成させるまでに
除外する個数は $O_\epsilon(rP^{1-\theta})=o(N)$ であり、次の組を作るときは除外を解除する。

$b$ を固定する。各 $p$ について §2 で $b$ と両立しない符号を一つ選び、
その符号を取る指示関数を $I_p(j)$、一周期での平均を $\mu_p$ とする。
$(2a,d_p)=1$ なので (6) より $\mu_p\ge1/3$。
同じ組の異なる二素数について、中国剰余定理より
$(\mu_p-I_p)(\mu_{p'}-I_{p'})$ の一周期の和は零。余りの絶対値は $P^2$ 以下。
従って一組の寄与は
$$
 \sum_{j<H}\left(\sum_{p\text{ in group}}(\mu_p-I_p(j))\right)^2
 \le rH+r^2P^2.
$$
組内で $r/6$ 以下しか成功しない添字は高々 $36(H/r+P^2)$ 個。
全体で $N/24$ 以下しか成功しない添字では、少なくとも半数の組で $r/6$ 以下になる。
組と添字を二通りに数えると該当する添字は $72(H/r+P^2)$ 個以下。
これで $c=\theta/6$ として (1) と局所判定数の主張を得た。

## 7. 小さい素数ですべて局所平方になる合同類の内部

[既存の局所平方の構成](https://github.com/porarrirr/yamamura-conjecture/blob/0bf869b2d7ad6362aa33e75784e5bb54211aeab7/research/strategies/growing-local-square-deserts.md)
との関係を示す。ここでは小素数の上限を抑える代わりに、同じ合同類の中での非平方性を扱う。
$X=\sqrt{(8/5)2^k}$ とし
$$
 Z=H^{c/4},\qquad
 A=\prod_{3\le l\le Z,\ l\ {\rm prime}}
       \left(l\prod_{i=1}^{l-1}(l^i-1)\right).
$$
$\log A=O(Z^3\log Z)=o(H^c)$ なので §6 の $a=A$ が使える。
$[X,1.01X]$ は strict Q3 に入り、$AH=o(X)$。
この中の $m\equiv1\bmod 2A$ の連続する任意の $H$ 項を取る。
全項が **すべての素数 $l\le Z$ で局所平方** になる一方、
$O_\epsilon(H^{1-c})$ 項を除いて §1 の多数の局所非平方が $P<p\le2P$ にある。
実際、後半は (1) の強い方を $b=1$ に適用すればよい。前半を確認する。

奇素数 $l$ では $l^e\le n<l^{e+1}$、$h=\lfloor n/l^e\rfloor$ とすると
$$
 l^eF_n\equiv\left(\sum_{j=1}^{h} Z_0^j/j\right)^{l^e}\pmod l
$$
（$Z_0$ は多項式変数）。括弧内の各根 $\alpha$ はある $i\le l-1$ で
$\mathbb F_{l^i}$ に入る。$\alpha\ne0,1$ なら $n\equiv1\bmod(l^i-1)$ から
$G_n(\alpha)=1$。零でも 1、$\alpha=1$ でも $n\equiv1\bmod l$ により同じ。
終結式には最高次係数の偶数乗だけが残り、単元平方となる。

2 では $t=2^{k-2}$、$6t<n<7t$ とする。非自明な $n$ 乗根 $\zeta$ に対し
$y=\zeta^t$ と置くと
$$
 2^kF_n(\zeta)/y^4\equiv
 B(y)=1+2(y^{-2}-y^2)+4(y^{-3}+y^{-1}+y)\pmod8.
$$
これは分母が $t$ の倍数の項だけを残した式である。
$B(y)B(y^{-1})\equiv1+4(y^4+y^{-4}+y^3+y^{-3})\pmod8$。
逆数対について掛けると、括弧の総和は $-2$（$n>4$ で $t$ は $n$ と互いに素）。
よって正規化した終結式は $1\bmod8$ で、2 進平方である。

## 8. 指定した素数を含む有限証明書

$$
 q=319\cdot2^{602}+1,\qquad m=q+2j\quad(0\le j<128).
$$
[再現用スクリプト](../../Yamamura/Research/check_sublog_root_windows.py) はまず
$3^{(q-1)/2}\equiv-1\pmod q$ を検査する。
$q$ の各素因数で 3 の位数は $2^{602}$ の倍数となり、各素因数は $\sqrt q$ より大きい。
従って $q$ は素数。全項で $6\cdot 2^{1220}<4m^2<7\cdot 2^{1220}$。

先頭だけなら一つの素数 $p=1291$ で足りる。
$$
 2p^{118}<q^2<3p^{118},\quad q^2\equiv619\pmod{1290},\quad
 2^{619}\equiv848,\quad 3(1+848)\equiv1256,\quad 1256^{645}\equiv-1\pmod p.
$$
従って §2 で $D(q)$ は非平方となる。

$5\le p\le500000$、$p\equiv3\pmod8$ で §2 の同じ $e=e(p)$ が全項に使える素数は
347 個、全項で (2) が非零のものは 332 個。これらに対し負を 1、正を 0 とした
128 行 332 列の行列の $\mathbb F_2$ 階数は **128**。各行で負は 140–190 個、先頭で 170 個。
全列が全行で単元の符号なので、任意の非空な行集合の判別式の積が有理平方なら
対応する行和が零になる。従って **128 個の平方類は独立** であり、それぞれでガロア群は対称群。
これは漸近評価の閾値を使わない独立の計算である。

## 9. 検証と限界

[Lean モジュール](../../Yamamura/Research/SublogRootWindows.lean) の
`row_bound` は (7) と §6 に共通の二次モーメントの展開・評価を、
`sparse_hits` は §6 の一組の例外数評価を仮定付きで証明する。
解析、有限体での評価、区間への適用、有限証明書は Lean の外にある。
Lean/Mathlib 4.36.0、Python 3.14.5 で次を実行した。

```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 Yamamura/Research/check_sublog_root_windows.py
lake env lean Yamamura/Research/SublogRootWindows.lean
python3 scripts/verify.py --report .lake/sublog-imports.json
```

8 テスト成功。整数検算は 0.20 秒、最大常駐 20,987,904 bytes。
検証は 4208 ジョブ、両モジュールの再検査、import・公理監査を通過。
研究モジュールは直接 6、推移的 2687 imports。検証全体は 630.57 秒、
最大常駐 2,569,224,192 bytes。固定目標は未解決で、経路の変更はない。

**残る点ごとの問題。** $L=\operatorname{lcm}(1,\ldots,m^2)$、
$W_m=\operatorname{Res}(G_{m^2},LF_{m^2})$ とする。
$b=1$ の成功は $W_m$ が非平方、従って奇付値素数が存在することを意味する。
検出に使った $p$ 自身で $v_p(W_m)$ は零である。
[全スカラーの場合の平行移動 #813](https://github.com/porarrirr/yamamura-conjecture/blob/2a56fb2d6009c76f7ef9dfd00841b09b06ef388e/research/strategies/scalar-translate-reciprocity.md)
はこの存在を得た項に適用できる。元の指標積が $+1$ になること自体は排除していない。

実際この範囲の検査だけでは点ごとの主張に届かない。$X=\sqrt{(8/5)2^k}$ とし、
$M=\operatorname{lcm}(1,\ldots,\lceil 2P\rceil)$ とすると $\log M=O(P\log P)=o(\log X)$。
従って $[X,1.01X]$ に $m\equiv1\pmod M$ が存在し、strict Q3 に入る。
全 $p\in\mathcal P$ で $x^{m^2}=x$、$G_{m^2}(-2)=1\pmod p$ となり全符号が正になる。
この構成は局所検査の限界を示す。これらを含む残った各 $m$ で、別の素数や別の先頭桁も使い
$W_m$ の奇付値素数の存在を強制することが未解決である。
