# 対数冪の短い区間における奇平方の例外数

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) と
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の数学的証明候補。
グラフの `local-signed-concentration` に対応する。
[Lean で検証する有限部分](../../Yamamura/Research/LocalBandEntropy.lean) と
以下の紙上の漸近評価を区別する。対数は自然対数とする。

## 1. 主張

$0<\epsilon\le1$、$B>0$、正整数 $d$ を固定し、$X$ は十分大きいとする。
$H=\lfloor(\log X)^\epsilon\rfloor$ とおく。$0\le i<H$ について

$$
  m_i=Q(i)\in[X,1.01X],\qquad m_i\ \text{奇数}
$$

とする。$Q\in\mathbb Z[T]$ は $1\le \deg Q\le d$ で、非定数係数の最大公約数は
相異なる素因数を高々 $(\log H)^B$ 個持つとする。係数は $X$ とともに動いてよい。
特に $Q(i)=m_0+2ai$ で $a=1$ または $a$ が任意の素数の場合を含む。
$D(m)=\operatorname{disc}(F_{m^2})$ と書く。

**短区間での結論。** 任意の $\alpha>0$ と任意の $b\in\mathbb Q^\times$ に対し、

$$
 \#\{0\le i<H:[D(m_i)]=[b]\}\ll_{\epsilon,B,d,\alpha} H^\alpha,\qquad
 \#\{0\le i<H:\operatorname{Residual}(m_i)\}\ll_{\epsilon,B,d,\alpha} H^\alpha. \tag{1}
$$

ここで角括弧は有理平方類。二つ目は素数根と合成数根の合計を抑える。
さらに $b=1$ の一つ目は[既存の同値定理](../../Yamamura/Research/OddSquareReduction.lean)
により、対称群の結論を満たさない添字の個数を抑える。
例えば長さ $H$ の連続する奇数では、同じ平方類を持つ項の最大個数は
$H^{o(1)}$、相異なる平方類は $H^{1-o(1)}$ 個以上になる。
これは平方類の**個数**であり、独立な平方類の個数ではない。

より詳しくは $0<\eta<1/4$ を固定し、$P=H^\eta$、$L=\log P$、$l=\log L$ とする。
区間全体に共通な第2帯域の素数 $p\equiv7\bmod8$ から
$\mathcal P\subset(P,2P]$、$|\mathcal P|\gg P/(L^4 l^C)$ を選べる。
ここで $C$ は固定定数。$0<\tau\le1$ と各素数の符号 $\sigma_p=\pm1$ を任意に固定する。
次の不等式を満たす添字は高々 $P^{1+o(1)}$ 個である。

$$
 \left|\sum_{p\in\mathcal P}\sigma_p
     \left(\frac{3(1+2^{m_i^2})}{p}\right)\right|\ge \tau|\mathcal P|. \tag{2}
$$

評価は $Q$、符号に一様で、例外の集合はそれらに依存してよい。
$\eta<\alpha$ と取れば (1) が従う。$p\equiv7\bmod8$ なので 2 の位数は奇数で
$2^{m_i^2}\ne-1$。全符号を正にすれば、[残余条件](../../Yamamura/Research/OddSquareCriterion.lean)
を満たす根は必ず (2) に入る。実際の判別式については、$n=m_i^2$、$G_n=F_n'$ として

$$
 D(m_i)=n\,p^{-e(n-1)}\operatorname{Res}(G_n,p^e F_n).
$$

$2p^e<n<3p^e$ なら $p^eF_n$ は法 $p$ で $(Z+Z^2/2)^{p^e}$ に等しい。
$G_n$ はモニックで次数は偶数なので、終結式は平方単元倍を除き
$G_n(-2)=(2^n+1)/3$ に等しい。これは $p\mid n$ でも成り立つ。
よって $b$ の $p$ 進単元部分の符号を $\sigma_p$ に取れば、$[D(m_i)]=[b]$ は
各項を $+1$ にする。$v_p(b)$ が奇数ならそもそも一致しない。

**先行する評価との差。**
[#829](https://github.com/porarrirr/yamamura-conjecture/blob/83f23073a0a779e4005d24ae62540c429ff21cf0/research/strategies/sublog-root-windows.md)
はこの長さの等差数列で $O(H^{1-c})$、より多くの素因数を持つ公差も許した。
[#945](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/research/strategies/signed-band-concentration.md)
の全次数に対する $\exp(O((\log\log X)^2))$ はここでは $H$ を超える。
本稿では小さい方の位数因子を $L^A$ 程度とし、短区間の添字の差から衝突を制限する。
偏りがあれば行を一つ固定して列のエントロピーを下げる。その減少の総量が
$O(\log L)$ に過ぎないことが鍵である。全ラベルの同時近似を要しない。
以下、まず必要な素数の性質を切り出す。

## 2. 二つの位数因子と符号の表

$A>\max(12,B+4)$ を固定し、$R=L^A$、$J=L^3$、$S=P/(JR)$ とする。
$\mathcal J$ を $[\sqrt L,2\sqrt L]$ にある相異なる素数6個の積全体とする。
$j\in[J,64J]$、$|\mathcal J|\asymp J/l^6$ であり、どの $j$ も
$\Lambda_0=\prod_{\sqrt L\le q\le 2\sqrt L,\ q\ {\rm prime}}q$ を割るので
$\log\Lambda_0=O(\sqrt L)$。

§§5–7 で次を示す。固定した十分小さい $\theta,\delta>0$ があり、行を
$R<r\le2R$ の素数、列を $S/512\le s\le S$ の平方自由な $P^\theta$ 超の素因数のみを
持つ整数として、相異なる組 $(r,s)$ を $\gg P/(JL l^C)$ 個選べる。各組には一つの
$j\in\mathcal J$ と素数 $p$ が対応し、

$$
 p=1+2jrs\in(P,2P],\quad p\equiv7\bmod8,\quad
 2p^e<X^2<(1.01X)^2<3p^e,\quad
 r\mid\operatorname{ord}_p(2),\quad
 D_s:=\gcd(s,\operatorname{ord}_p(2))>P^{1/2+\delta}. \tag{3}
$$

指数 $e\ge1$ は $p$ ごとに取る。$D_s$ も各組に依存する。
$Q$ が定数多項式になる素数を含む行・列は使わない。$p-1$ の素因数の
範囲から $(j,r,s)$ が一意に復元できるから、選んだ素数に重複はない。

行集合 $U$、列集合 $V$ には使った行・列を全て含め、未使用のものを省いてよい。
$|U|\ll R/l$、$|V|\ll_\theta S/L$（一変数の上界篩）だから、辺密度
$\rho=|\mathcal P|/(|U||V|)$ は $l^{-O(1)}$ 以上で
$|U|\gg R/l^{O(1)}$、$|V|\gg S/(L l^{O(1)})$。

(2) の左の和の符号を固定し、必要なら全 $\sigma_p$ を反転する。
さらに $m_i^2\bmod\Lambda_0$ を固定する。以後 $n_i$ 自体は整数 $m_i^2$ とする。
各行のラベルを $x_r=n_i\bmod r$、各列のラベルを $y_s=n_i\bmod s$ とする。
中国剰余定理により、辺の寄与は

$$
 f_{rs}(x,y)=\sigma_p\chi_p(3(1+a b^x g^y)),\qquad
 \operatorname{ord}(b)=r,\qquad\operatorname{ord}(g)=D_s
$$

と書ける。$\chi_p$ は二次指標、$a,b,g$ は $j,r,s$ の射影に対応する 2 の冪。
ここでは (3) と $\operatorname{ord}_p(2)\mid jrs$ を使った。空きマスでは $f=0$ とする。
どの残った添字でも全マス平均は $\tau\rho$ 以上である。

## 3. 短い添字から生じる衝突の上限

固定した符号と剰余の例外集合を $T$ とし、**任意の** $E\subseteq T$、
$|E|\ge P$ を取る。$i$ を $E$ から一様に取り、$x_r,y_s$ の周辺分布を
$\mu_r,\nu_s$ とする。確率分布 $\lambda$ の衝突確率を
$c(\lambda)=\sum_z\lambda(z)^2$ と書く。

$$
 \mathbb E_{r\in U} c(\mu_r)\ll\frac{L l^{O(1)}}{R},\qquad
 \mathbb E_{s\in V} c(\nu_s)\ll\frac{L l^{O(1)}}{S}.                 \tag{4}
$$

まず $i\bmod r,i\bmod s$ に対して示す。相異なる $i,i'$ の差の絶対値は
$H=P^{1/\eta}$ 未満である。差を割る行の個数は $\le\log H/\log R$。
差を割る $P^\theta$ 超の素数は $1/(\eta\theta)$ 個以下であり、平方自由性から
該当する列は $2^{1/(\eta\theta)}$ 個以下である。
独立な2回の抽出における等しい添字の寄与は $1/|E|$。
これを足し、行と列の個数の下限を使う。
次に法を構成する各素数で $Q^2$ は非定数多項式なので、各値の逆像は
高々 $2d$ 個である。中国剰余定理を使い、Cauchy–Schwarz によって
衝突確率はそれぞれ高々 $2d$ 倍、$(2d)^{1/\theta}$ 倍にしか増えない。
巨大な $m_i^2-m_{i'}^2$ の素因数を数えない点が重要である。

**独立にしたときの平均。** 各辺について $x\ne x'$ なら

$$
 \left|\frac{1}{s}\sum_{y\bmod s} f_{rs}(x,y) f_{rs}(x',y)\right|
 \ll\frac{\sqrt p}{D_s}\ll P^{-\delta}.
$$

実際、$g^y$ の平均を $\mathbb F_p^\times$ 上の $z^{(p-1)/D_s}$ の平均に置き換える。
二つの二項式の根は単純で、$b^x\ne b^{x'}$ なので両者は交わらない。
積に [Weil の指標和評価、定理5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf)
を使う。最高次係数を除いても絶対値は変わらず、$z=0$ の削除は和で高々1。
対角では積が1だから、$y$ について Cauchy–Schwarz を使うと

$$
 \left|\sum_{x,y} \mu_r(x)\nu_s(y) f_{rs}(x,y)\right|
 \le \sqrt{s\,c(\nu_s)}\sqrt{c(\mu_r)+O(P^{-\delta})}.
$$

空きマスでも成立する。全マスにわたる右辺の平均は (4) から
$O(L l^{O(1)}/\sqrt R)+O(\sqrt L\,l^{O(1)}P^{-\delta/2})=o(\tau\rho)$。
一方、同じ添字から取った二つのラベルによる平均は $\tau\rho$ 以上である。
よってある行では、同じ添字での期待値から独立にしたときの期待値を引くと、
列平均で少なくとも $\tau\rho/2$ 残る。この行は $E$ に依存してよい。

## 4. 条件付け一回の費用と回数

$I=\{(s,y):s\in V,0\le y<s\}$、$q_E(s,y)=\nu_s(y)/|V|$ とする。
$\mathcal L(q)=\sum_{z\in I} q(z)\log q(z)$ とおき、$0\log 0=0$ とする。
$E$ が空のときの分布は任意に定義する。$|E|\ge P$ なら (4) により

$$
 -\log|I|\le\mathcal L(q_E)\le\log c(q_E)\le\log u,\qquad
 u=\frac{C_1 L l^{C_2}}{S|V|},\qquad \log(u|I|)=O(l).              \tag{5}
$$

最初の二つは一様分布との比較と対数の凹性から従う。
$C_1,C_2$ を十分大きく固定する。$c(q_E)=\mathbb E_s c(\nu_s)/|V|$ である。

§3 末尾の行ラベル $x$ で $E$ を空でない部分 $F_x$ に分け、
$w_x=|F_x|/|E|$、$p_x=q_{F_x}$、$q=q_E=\sum w_x p_x$ とする。
$f_x(s,y)=f_{rs}(x,y)$、$t=\tau\rho/10$ とすれば

$$
 5t\le\sum_x w_x\sum_{z\in I}(p_x(z)-q(z)) f_x(z).
$$

ここから導く有限評価を [LocalBandEntropy](../../Yamamura/Research/LocalBandEntropy.lean)
で形式化した。$|f|\le1$、$0<t\le1/2$ に対して

$$
 \sum_z p(z)\log(p(z)/q(z))
 \ge t\sum_z(p(z)-q(z))f(z)-2t^2.
$$

これは $p(z)>0$ のとき $\log v\le v-1$ を
$v=q(z)(1+tf(z))/p(z)$ に用い、$\log(1+tf)\ge tf-2t^2$ として和を取ればよい。
$p(z)=0$ の項では $q(z)(1+tf(z))\ge0$ を使う。混合の恒等式から

$$
 \sum_x w_x(\mathcal L(p_x)-\mathcal L(q))\ge 3t^2.
$$

各増分は $b_0=\log |I|$ 以下である。占有された行ラベルの数を $N\le 2R$ とする。
$w_x b_0N<t^2$ のラベルの合計寄与は高々 $t^2$。
増分が $t^2$ 未満のラベルの合計寄与も高々 $t^2$。
従って `select` は、ある $x$ で

$$
 |F_x|\ge |E|/M,\quad \mathcal L(q_{F_x})\ge\mathcal L(q_E)+t^2,
 \qquad M=2R b_0/t^2
$$

を与える。これを繰り返す `exception_bound` の仮定は (4) による衝突上限と
上記の分割条件 `Separates` であり、いずれも大きさ $P$ 以上の部分集合のみに課す。
$k=\lfloor\log(u|I|)/t^2\rfloor+1$ と取ると、$|T|\ge P M^k$ なら
$k$ 回後にも大きさは $P$ 以上で、(5) の上限を超えてしまう。
ゆえに $|T|<P M^k$ である。$k=l^{O(1)}$、$\log M=O(l)$、$\log\Lambda_0=O(\sqrt L)$
なので、符号と最初の剰余を戻した個数も

$$
 2\Lambda_0 P M^k \le P\exp(O(\sqrt L)+l^{O(1)})=P^{1+o(1)}.
$$

特に、残った個数の上限が $P$ を大きく下回るような議論にはなっていない。
以下で (3) と表の密度を証明する。

## 5. 一つと二つの帯域の同時分布

$K=\log(X^2/(5/2))\asymp P^{1/(\epsilon\eta)}$ とする。
非零で $0\le\psi\le1$ の滑らかな関数を $(-1/100,1/100)$ に台を持つように取り、

$$
 w(v)=\sum_{a\in\mathbb Z}\psi((v-a)L),\qquad
 \beta=\int_0^1w\asymp L^{-1},\qquad W(x)=w(K/\log x).
$$

$P<x\le2P$ で $W(x)>0$ なら $|K-e\log x|<0.02$ となる正整数 $e$ があり、
(3) の範囲条件を満たす。ある固定した $\nu>0$ で以下が成り立つ。

* 素数について、任意の固定 $D>0$ で
$$
 \sum_{v\le P^\nu}\max_{(a,v)=1}
 \left|\sum_{\substack{P<p\le2P\\p\equiv a\bmod v}}W(p)\log p
               -\frac{\beta P}{\varphi(v)}\right|\ll_D P/L^D.          \tag{6}
$$
* 整数 $x\in(P,2P]$ を法 $v\le P^{4/5}$ の任意の一つの剰余類に制限した
  $W(x)$ の和は $\beta P/v+O(P^{1-\nu}/v)$。
* $r\in U$ の大きさの素数と、相異なる $j,j'\in\mathcal J$ を固定する。
  $s\in[S/512,S]$ のうち $1+2jrs$ と $1+2j'rs$ がともに $(P,2P]$ にある
  実区間を $I_0$ とする。任意の法 $v\le P^\nu$ と剰余 $a$ に対して
$$
 \sum_{\substack{s\in I_0\cap\mathbb Z\\s\equiv a\bmod v}}
    W(1+2jrs)W(1+2j'rs)
 =\frac{\beta^2 |I_0|}{v}+O(S P^{-\nu}/v).                            \tag{7}
$$

### 微分評価と二つの位相

$w$ の Fourier 係数は $O_D(L^{-1}(1+|h|/L)^{-D})$ で、絶対和は有界、
$|h|>P$ の部分は $O(P^{-4})$ とできる。
使う [van der Corput の微分評価](https://doi.org/10.1016/j.indag.2015.11.009) の形は次である。
固定 $k\ge2$ と $\xi>0$ に対し、長さが高々 $N$ の区間で
$|F^{(k)}|\asymp U_0/N^k$、$N^\xi\le U_0\le N^{k-\xi}$ なら、指数和は
$O(N^{1-\sigma})$ となる。ただし $\sigma>0$ は固定できる。
短い部分区間でも同じである。実際 $k=2$ なら
$O(\sqrt{U_0}+N/\sqrt{U_0})$ でよい。帰納段階で $U_0=N^u$、
$0<\xi<1/2$ とし、$H_0=\lfloor N^{\max(1-u/2,\xi/4)}\rfloor$ まで差分を取る。
$h<H_0 N^{-\xi/8}$ の寄与は自明評価でよく、残りの位相の $k-1$ 階の
パラメータは $U_0h/N$ に比例する。指数は $\xi/4$ と $k-1-\xi/4$ の間に入るので、
通常の差分不等式で帰納できる。部分区間が $H_0$ より短ければ自明評価でよい。

単一の整数和には $F(x)=hK/\log x$ の公式

$$
 F^{(k)}(x)=(-1)^k hK x^{-k}Q_k(\log x),\qquad
 Q_1(t)=t^{-2},\qquad Q_{k+1}(t)=kQ_k(t)-Q_k'(t)
$$

を使う。$Q_k(t)=(k-1)!t^{-2}(1+O_k(1/t))$ である。
法 $v$ 上で $N\asymp P/v\gg P^{1/5}$、$U_0=|h|K/L^2$ だから、
十分大きな固定 $k$ で全非零周波数を扱える。

(7) では $c=2jr,c'=2j'r$、周波数 $h,h'$ の少なくとも一方が非零とする。
$Z=\max(|h|,|h'|)$、$x=\log(cs)$、$\Delta=\log(c'/c)$ とおく。
$|\Delta|\gg 1/J$、$|\Delta|\ll1$。位相を $s$ で $k$ 階微分し
$(-1)^k K s^{-k}$ をくくると

$$
 hQ_k(x)+h'Q_k(x+\Delta)+O_k(Z/(PL^2)).
$$

ここで実際の引数の $+1$ も微分しており、
$(cs/(1+cs))^k=1+O_k(1/P)$ を使った。
**一方の微分次数での相殺を許す。**
$k$ と $k+1$ の両方を使うと、係数行列の行列式の絶対値は
$\asymp_k|\Delta|L^{-6}$ である。実際、$Q_{k+1}/Q_k=k+2/x+O_k(x^{-2})$
の導関数は $-2/x^2+O_k(x^{-3})$。これは $1/x$ の有理関数の展開なので微分できる。
従ってどの点でも一方の正規化した微分の絶対値は $\gg_k Z L^{-7}$。
$O_k(Z/(PL^2))$ は吸収される。正規化した微分を $\log s$ で微分したものは
$O_k(Z/L^2)$ だから、$\log s$ の区間を長さ $L^{-9}$ 以下の $O(L^9)$ 個に分け、
各部分の中央で大きい方を選べば部分全体でその絶対値は定数倍の範囲に入る。
法 $v$ 上の長さの尺度は $N\asymp S/v\gg P^{1/2}$、
パラメータは定数倍を除いて $KZ L^{-7}$ 以上 $KZ$ 以下である。
$k$ を初めから十分大きく取り、各部分に同じ $N$ の評価を使えば (7) を得る。
ここでは $v\le P^{1/4}$ で議論してから $\nu$ を小さくできる。

### 素数の重み

(6) は [#944 §2](https://github.com/porarrirr/yamamura-conjecture/blob/df946139b8c5a6eb5abf576ea8f33591c325f211/research/strategies/short-window-binary-rank.md)
の固定指数での議論を使う。零周波数には
[Bombieri–Vinogradov](https://kskedlaya.org/18.785/bombieri.pdf) を適用する。
非零周波数では任意の線形位相を加え、$U_0=|h|K/L^2$ とする。
$\Lambda$ を von Mangoldt 関数、切断位置を $P^{1/8}$ として

$$
 \Lambda=\mu_{\le}*\log+\Lambda_{\le}
      -\mu_{\le}*1*\Lambda_{\le}+\mu_{>}*(1*\Lambda_{>}).
$$

短い項は消え、第一、第三項は $P^{1/4}$ 以下の因子を固定して残りを微分評価する。
対数の重みは部分和分で処理できる。最後の項は両変数を二進分割し、長い方を
$m\asymp M$、短い方を $b\asymp N$ とする。$M\ge N\gg P^{1/8}$、$MN\asymp P$。
係数は $O(L)$ 以下である。$m$ について Cauchy–Schwarz を使って展開すると、
対角項は $O(L^4M^2N)$。$b\ne b'$ の場合、$m$ の $k$ 階微分に現れる
$Q_k(\log(mb))-Q_k(\log(mb'))$ の大きさは
$\asymp_k |b-b'|/(NL^3)$ である。従ってパラメータは
$U_0|b-b'|/(NL)$ に比例し、$1/(\epsilon\eta)>4$ より固定した正の冪以上である。
十分大きな固定 $k$ で非対角和は $O(L^4 M^{2-\sigma}N^2)$。
線形位相は2階以上の微分で消える。これで $\Lambda$ の和は一様に冪節約できる。
合同条件を加法指標の平均で入れ、素数冪を法ごとに $O(P^{1/2}L^2)$ で除く。
最後に $\nu$ を全ての節約より小さく取る。

## 6. 位数の二因子を持つ素数を数える

以下の篩は素朴な包除で足りる。$z=P^\theta$ とする。
局所的に高々3個の禁止類を持つ整数の篩、または素数について禁止密度
$1/\ell$ か $1/(\ell-1)$ の篩で、各局所密度が1未満とする。
主項は独立積の上下定数倍まで必要である。小素数 $\ell\le3$ は上界では
外してよく、下界では固定した局所因子を使う。
素数を $(z^{2^{-i-1}},z^{2^{-i}}]$ ごとに分け、各組について包除を
$2(i+b)$ 項とその一つ前で切った上下界を $U_i,L_i$ とする。
上界は $\prod U_i$、下界はそこから $\sum_i(U_i-L_i)\prod_{j\ne i}U_j$ を引いたもの。
独立なモデルでは組ごとの積は Mertens の定理で一様に正の定数以上、
上下の差は $C^{2(i+b)}/(2(i+b))!$ 以下である。$b$ を大きい固定整数にすれば
主項に対する相対誤差の総和は $1/4$ 以下になる。
展開で現れる平方自由な法は $z^{C_0}$ 以下で
$C_0=\sum_{i\ge0}2(i+b)2^{-i}$。各々の剰余誤差には高々
$O(1+\log\log P)$ と禁止剰余の個数 $3^{\omega(v)}$ を掛ければ足りる。
以降は $C_0\theta<\min(\nu/4,1/20)$ としてから $\delta<1/40$ を十分小さく取る。

### 全体の下限

一組の $j,r$ を固定し、$p\equiv7\bmod8$、$p\equiv1\bmod jr$ で
$s=(p-1)/(2jr)$ が $P^\theta$ 超の素因数しか持たない素数を数える。
$s$ は奇数である。奇素数 $\ell\le z$ で $\ell\mid s$ を除く密度は、
$\ell\mid jr$ なら $1/\ell$、それ以外で $1/(\ell-1)$ になる。
(6) を法 $8jrv$ で使える。$j,r$ ごとに別々に和を取っても固定対数冪の損失なので
任意の対数節約で吸収できる。$W(p)$ の重みの総和は少なくとも

$$
 \gg\frac{\beta P}{jr\,\theta L^2}.                                  \tag{8}
$$

実際、素数の重み $\log p$ を外すと $1/L$、篩積から $1/(\theta L)$ を得る。
$jr/\varphi(jr)$ は有界である。$r$ が $Q$ の非定数係数を全て割るものは
先に除く。残る $r$ についての逆数和は $\asymp 1/l$。
$j$ の逆数和は $\asymp1/l^6$ なので総和は $\gg_\theta P/(L^3 l^7)$ である。
表現は一意である。実際 $(p-1)/2$ の $z$ 以下の部分はちょうど $jr$ であり、
$j$ の6素因数と $r$ は別の範囲にある。

$s$ が平方自由でないものは $O(P\sum_{a>z}1/a^2)$ 個以下である。
$Q$ が定数になる素数が $s$ を割る場合も $O(P(\log H)^B/z)$ 個以下である。
両方とも無視できる。

### 小さい因子 $r$ を位数に残すための外部入力

ここだけで
[OpenAI, *Primitive roots for every admissible integer base*, Proposition 2.2 と Lemma 2.3](https://mathcommunity.github.io/oai-math-revised/papers/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf#page=6)
の底 2 の評価を使う。$5\le r\le\exp(L^{0.3})$ の素数に対し

$$
 \#\{P<p\le2P:p\equiv1\bmod r,\quad 2^{(p-1)/r}\equiv1\bmod p\}
 \ll\frac{P}{r(r-1)L}+P^{1-10^{-6}}.                              \tag{9}
$$

これは外部論文から引用した評価であり、このリポジトリで形式検証していない。
$2R=2L^A\le\exp(L^{0.3})$ は十分大きい $P$ で成立する。
$r\nmid\operatorname{ord}_p(2)$ の場合を全て除いても、
$O(P/(RL)+RP^{1-10^{-6}})$ 個しか失わない。
[#927 の (K)](https://github.com/porarrirr/yamamura-conjecture/blob/dc922d2ccb73d04f82a785f30f0129308f90729d/research/strategies/adaptive-two-factor-band2.md)
のように $r$ が $P$ の固定正冪になる範囲には (9) を拡大しない。

### 列上の大きな位数

$\operatorname{ord}_p(2)\le P^{1/2-\delta}$ なら
$p\mid\prod_{a\le P^{1/2-\delta}}(2^a-1)$ であり、その対数から
全体で $O(P^{1-2\delta})$ 個を除けばよい。$D_s>P^{1/2-2\delta}$ が残る。
$D_s\le P^{1/2+\delta}$ の場合には、この中間範囲にある $s$ の約数 $d'$ を数える。
$d'$ は $z$ 以下の素因数を持たず、この範囲で

$$
 \sum_{d'}1/d'\ll\delta/\theta.
$$

実際、二進区間ごとに長さ $D$ に対し、1禁止類の上界篩で
$O(D/(\theta L))$ 個、区間数は $O(1+\delta L)$ となる。

固定した $j,r,d'$ で $s=d'v$ と書き、$v$ と $1+2jrd'v$ に素因数 $\le z$
がないという上界篩を使う。§5 の単一整数和の評価を法 $2jrd'w$ に使える。
これは $w\le z^{C_0}$ で $P^{4/5}$ 以下である。禁止類が一つになる
$\ell\mid 2jr$ の補正は有界。各 $w$ で誤差は
$O(2^{\omega(w)}P^{1-\nu}/(jrd'w))$ なので、和でも主項より小さい。
重み付き上界は $O(\beta P/(jrd'\theta^2 L^2))$。
(8) と比較して総損失は相対的に $O(\delta/\theta^2)$ である。
$\delta$ を十分小さく選び、重みが少なくとも $\gg P/(L^3l^7)$ 残る。

## 7. 同じ行と列に載る素数の重複

(3) を満たす組について $M_{rs}$ を許された $j$ 上での $W(1+2jrs)$ の和とする。
$N=\sum M_{rs}\gg P/(L^3l^7)$ と置く。$W\le1$ より二乗和の対角部分は $N$ 以下である。
非対角部分は固定した $r,j\ne j'$ ごとに $s,1+2jrs,1+2j'rs$ の
どれも $z$ 以下の素因数を持たないという上界篩を使う。
$3$ 超で $rjj'(j-j')$ を割らない素数には禁止類が三つある。
残る素数の補正は

$$
 \ll \prod_{\ell\mid 6rjj'(j-j')}\left(1+C_3/\ell\right)\ll l^{O(1)}
$$

で足りる。実際その素数は $L$ の固定冪以下にある。
(7) により固定した三つ組の重みは $O_\theta(S\beta^2 l^{O(1)}/L^3)$。
誤差の総和は $\ll SP^{-\nu}(1+\log\log P)\sum_{v\le z^{C_0}}3^{\omega(v)}/v$
であり、最後の和は Euler 積により $O(L^3)$ である。
したがって

$$
 \sum_{r,s}M_{rs}^2 \le N + O(RJ^2 S l^{O(1)}/L^5).
$$

Cauchy–Schwarz から

$$
 \#\{(r,s):M_{rs}>0\}
 \ \ge\frac{N^2}{N+O(PJ l^{O(1)}/L^5)}
 \ \gg\frac{P}{JL l^{O(1)}}.
$$

最後は $J=L^3$ を使った。各組で一つを選べば §2 の表が得られる。
従って (2)、(1) が従う。
