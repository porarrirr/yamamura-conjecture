# 調和逆元の全桁の最小距離と、少数の係数に絞るときの損失

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) の `odd-prime-witness` に関する紙上の部分結果。
[Cullinan–Gajek-Leonard](https://arxiv.org/abs/2401.14138) の定数項 1 を固定し、
[ノルムと一次係数の稿](harmonic-norm-gcd-bound.md) の法を一度に使う。
**固定入力での $31n^2/(384B)$ の上界は未証明**。以下は残余条件を使わず、全ての奇素数根を対象にする。

* 全 $d$ 成分なら $\log(1/\rho_M)=\max(\log C,\log L)+O(\log n)$。
  ある閾値より短いベクトルは全て同じ有理直線上にあり、最小分母が決める。
  法 2 の位置を指定した非斉次距離にも同じ制約がある。
* 実際の調和係数で $\log C\le\log R-(2^{2/3}/3-o(1))n^{4/3}$。
  これは全素数・全深さでの二番手以下の上界である。
  $\log G$ について同じ引き幅は示していない。
* 全成分を高さ $2n^3L$ 未満の整数で混ぜて $r=32B$ 成分にすると、
  ほとんど全ての行の選択で $\log(1/\rho_M)=\max(\log C,(\log M)/r)+O(n)$。
  ここで固定した調和係数には確率仮定を置かない。
  元の $r$ 個の添字に絞る場合の別の障害を、円分環での逆元の例で示す。
* §5 では乗数の最小化を外し、**最初の $k<d$ 係数だけ、精度 $s<t$ だけ**で調べられる
  短い斉次合同の個数に帰着する。各係数の桁を区間に分ける必要はない。

## 1. 分母から距離へ、全成分の場合の逆向き

$q$ は奇素数、$n=q^2$、$d=n-q$、$B=2^{\omega(q-1)-1}$、$Q=n^2/B$。
$L=\operatorname{lcm}(1,\ldots,n)$、$\zeta=\zeta_n$ は原始根、
$O=\mathbb Z[\zeta]$ と置く。
$$
 A=L\left(1+\sum_{i=1}^n X^i/i\right),\qquad a=A(\zeta),\qquad
 F(T)=N_{\mathbb Q(\zeta)/\mathbb Q}(a+T),\quad R=F(0),\quad G=\gcd(R,F'(0)).
$$
$v=a^{-1}$ とそのべき基底の係数列 $(v_0,\ldots,v_{d-1})^{\mathsf T}$ を同一視する。
$e$ は最小正共通分母、$w=ev$、$C=R/e$、$V=\log C_*$、星は $p\equiv1\pmod n$ の部分。
$t=\lfloor\log_q L^{d-1}\rfloor$、$M=q^t$。
$q$ 進整な列 $x$ について $|\ |_{M}$ は絶対最小剰余の絶対値とし、
$$
 \rho_M(x)=\min_{1\le j<M}\frac{\max_i |jx_i|_M}{M},\qquad
 \Lambda(x)=\log(1/\rho_M(x)).
$$
単元成分が一つでもあれば距離は正である。

$a$ 倍の整数行列を $D$ と書く。$\det D=R$、$Dw=e\mathbf e_0$ なので、
$w$ の全成分の gcd は $e$ も割り、最小性により 1。
法 $q$ で $a\equiv L/n$ は単元定数だから $q\nmid R$、$e\mid R$、$v_0$ は $q$ 進単元。
[前稿 §§1–2](harmonic-norm-gcd-bound.md) より
$$
 C\mid G\mid C^2,\qquad L^d/(2q)\le R\le L^d,\qquad
 \|v\|_\infty\le 8/L.
$$
実際 $p\ne q$ では不分岐拡大上で $D$ の対角化行列が整可逆。
各原始根での深さを $a_1\ge\cdots\ge a_d$ とすると
$v_p(e)=a_1$、$v_p(C)=\sum_{i\ge2}a_i$。首位一意なら $F'(0)$ に最小項が一つで
$v_p(G)=v_p(C)$、同率なら $v_p(R)\le2v_p(C)$ となる。

$0$ 番を含む任意の部分列 $x=v_I$ で $j=e\bmod M$ は許される。従って
$$
 \rho_M(x)\le \frac{\|w_I\|_\infty}M\le\frac{8e}{LM}<\frac{8q}{C},
 \qquad \max(2V,\log G)\le2\log C<2\log(8q/\rho_M(x)).       \tag{1}
$$
$e\ge M$ でも $e$ 自身の大きさで剰余を上から抑えてよい。

**全成分での下界。** $H_0=2dL$ とする。
$D$ の各列は、$X^n=1$ で折り返した $A$ の係数列を巡回移動し、
各 $i<d$ で $d+(i\bmod q)$ 番の係数を引いたもの。各成分の絶対値は
$L+L/n$ 以下なので行和、列和とも $H_0$ 以下。$Dv=\mathbf e_0$ より $\|v\|_\infty\ge1/H_0$。
ここで $y$ を $jv$ の絶対最小剰余列とする。$\|y\|_\infty<M/H_0$ なら
$$
 Dy\equiv j\mathbf e_0\pmod M,\quad \|Dy\|_\infty<M
 \quad\Longrightarrow\quad Dy=b\mathbf e_0,\quad y=bv,\quad e\mid b.       \tag{2}
$$
$j\ne0\bmod M$ なら $b\ne0$。従って
$$
 \boxed{\min\{1/H_0,\|w\|_\infty/M\}\le \rho_M(v)\le\|w\|_\infty/M.}    \tag{3}
$$
特に $\|w\|_\infty<M/H_0$ なら右端が正確な距離で、最小を与える乗数は $\pm e\bmod M$ に限る。
それ以外の短さの評価には、$M$ 個のトーラス上の点を中心に辺 $\rho_M(v)$ の立方体を詰めると
$\rho_M(v)\le M^{-1/d}$。$M/e\le 2qC/L$ と合わせると
$$
 \max\{(\log M)/d,\log C-\log(8q)\}
 \le\Lambda(v)\le\max\{\log H_0,\log(4qd C)\}.
$$
$\log L\sim n$ なので $\Lambda(v)=\max(\log L,\log C)+O(\log n)$。
$\log C$ の所要定数の評価と全成分の距離評価は $o(Q)$ の差で同値である。
$V$ は完全分解部分に限るので、$V$ だけの上界から逆を導いてはいない。
また $\log G\le 2\log C$ には首位同率が残り、$\log G$ の上界と同じ定数で同値とは限らない。

**非斉次距離。** $P_2$ を $n$ 以下最大の 2 冪、$c=n-P_2$ と置く。
$a\equiv\zeta^{P_2}\bmod 2O$ より $e$ は奇数かつ $w\equiv\mathbf e_c\bmod2$。
$z$ を $v\bmod M$ の整数代表として
$$
 \sigma=\min_{0\le j<M}\operatorname{dist}_\infty(jz/M-\mathbf e_c/2,\mathbb Z^d)
$$
とすると $\rho_M(v)\le 2\sigma\le\|w\|_\infty/M$。
左は倍にして $2j\bmod M$ を使う（$j=0$ なら自明）。
右は $j\equiv e(M+1)/2\bmod M$ で
$2jz\equiv w+M\mathbf e_c\bmod 2M$ となることによる。
従って直線が最小を与える範囲では $2\sigma=\rho_M(v)$。
$\sigma$ が小さいとき、第 $c$ 成分が奇数で $hz\equiv0\bmod M$ の行には
$1/2\le\sigma\|h\|_1$ が必要である。非斉次化でこの直線は消えない。

## 2. 調和係数での全素数の引き幅

[旧 #430 §1](https://github.com/porarrirr/yamamura-conjecture/blob/8f01c3bde219f0f48ce9d47a8bb1b12e485969e2/research/strategies/triangular-stepanov-capacity.md)
の三角形の台による Stepanov の点数評価を、各素数の**最大深さ**に掛ける。
$$
 h=\lfloor(4n)^{1/3}\rfloor,\quad u=\lfloor h^2/4\rfloor,\quad
 T=\lfloor3h/2\rfloor-1,\qquad
 K=\max\{q,\lfloor(u-1+nT)/(2u)\rfloor\}.
$$
任意の $p\ne q$ で、原始 $n$ 乗根のうち $A$ が法 $p$ で消えるものは高々 $K$ 個。

* $p\le n$ では $P$ を $n$ 以下最大の $p$ 冪、$m=\lfloor n/P\rfloor$ とすると、
  還元は $(L/P)\sum_{i=1}^m (X^P)^i/i$。$m<p$ かつ $m\le n/p$ なので $m<q$、
  Frobenius は単射で非零根は高々 $m-1$ 個。
* $p>n$ では $f=A/L$ として $f(x)=0,\ x^n=1,\ x\ne1$ に旧 #430 を使う。
  要点を再掲する。$X^i Z^j Y^k$、$0\le i<u,\ 0\le k<h,\ 0\le j\le T-k$ の線形結合を取り、
  $Z=X^n, Y=f$ を代入する。この代入は単射である。非零係数がある最小の $j$ を取り、
  $X^{nj}$ で割ってから法 $X^n$ で見ると、
  $X=1-\exp(-z)$ により $f=1+z\bmod z^n$、基底変換後は
  $\exp(-iz)z^k$（$i$ は整数添字）となる。$uh\le n<p$ なので最初の $uh$ 階分の係数行列は
  階乗を払えば相異なる $-i$ での Hermite 補間の転置で可逆。
  $\mathcal D=X(1-X)\partial_X+n(1-X)Z\partial_Z+X(1-Z)\partial_Y$ は代入後
  $X(1-X)d/dX$ となる。$0\le b<2u$ で $\mathcal D^b$ の適用後に $Z=1,Y=0$ で恒等的に消すと、
  一回の作用で $X$ 次数は高々 1 しか上がらず、条件は高々 $\sum_{b<2u}(u+b)=4u^2-u$ 個。
  未知数は $u(h(T+1)-h(h-1)/2)\ge4u^2$ 個なので非零解がある。
  $x(1-x)\ne0$、$2u\le n<p$ ゆえ各点で重複度 $2u$ 以上、代入後の次数は $u-1+nT$ 以下である。

こうして $v_p(R)\le K v_p(e)$ が全素数で成立する。
$p$ ごとに一つの消滅点しか数えない判定、完全分解への射影、浅い部分の切断はいずれも不要である。
$$
 \boxed{R\mid e^K,\qquad V\le\log C\le (1-1/K)\log R
       =\log R-(2^{2/3}/3+o(1))n^{4/3}.}                    \tag{4}
$$
(3) から $\Lambda(v)$ にも右辺に $O(\log n)$ を加えた上界が成立する。
$\log R$ の主項は残る。首位が同率なら $v_p(G)=v_p(R)$ もあり得るので、
$G$ に対しては[前稿 (3)](harmonic-norm-gcd-bound.md) の別の上界を保つ。

## 3. 固定した添字を抜き出すと何が増えるか

$0\in I$、$r=|I|\ge2$、$g=\gcd_{i\in I} w_i$、$b=w_I/g$ とする。$q\nmid g$ である。
$b$ を消す独立な整数行 $r-1$ 本の最大絶対値和の最小値を $U_I$ とすると
$$
 \max\{(\log M)/r,\log(M/\|b\|_\infty)\}
 \le\Lambda(v_I)\le
 \max\{\log U_I,\log(M/\|b\|_\infty)\}.                     \tag{5}
$$
左は立方体と乗数 $e/g\bmod M$ である。右は $\rho<1/U_I$ の場合に各行と最小剰余列との内積が
絶対値 $M$ 未満の $M$ の倍数なので零となることによる。従ってその列は原始列 $b$ の非零整数倍。
$g$ が大きい場合と、短い剰余が別の有理方向を持つ場合とを分ける必要がある。
とくに $c\in I$ なら $g$ は奇数で $b\equiv(\mathbf e_c)_I\bmod 2$。
非斉次版でも $j\equiv (e/g)(M+1)/2\bmod M$ で $2\sigma_I\le\|b\|_\infty/M$ となり、
射影後の共通因子は残る。

### 円分環内での対照例

$q\ge5$、$\alpha=L-1$ とし、$A$ の代わりに
$$
 a'=\zeta^{-c}(\alpha-2\zeta),\qquad v'=1/a'
$$
を使う。他の記号にもプライムを付ける。$R'=\alpha^d\Phi_n(2/\alpha)$ は奇数で、
$O/(a')$ では 2 が単元、$\zeta=\alpha/2$ なので環は整数の像だけからなる。
この環で 1 の加法位数は $O$ に $m/a'$ が入る最小の正整数 $m$ だから
$e'=R'$。また $q\nmid R'$ なので §1 と同じ局所計算から $C'=G'=1$。
$\Phi_n(x)=(1-x^n)/(1-x^q)$ より
$L^d/(2q)\le R'\le L^d$（十分大きい $q$）。幾何級数の折り返しから
$\|v'\|_\infty\le 8/L$、$v'\equiv\mathbf e_c\bmod2$ であり、
$$
 v'_0=\frac{2^{d-c}\alpha^{c-1}(2^q-\alpha^q)}{\alpha^n-2^n}
$$
は $q$ 進単元である。ここでは $\alpha\equiv-1\bmod q$ を使った。
$a'$ 自体の法 $q$ の単元定数性、他の帯域の合同や微分恒等式は仮定に入れていない。

前稿の順序 $I=(0,c,\text{未使用の小さい添字から順に})$ で $2\le r\le q$ とする。
$1\le i<q$ では $X^d$ の還元の影響がないので
$$
 \alpha v'_i-2v'_{i-1}=\mathbf1_{i=c}.
$$
よって各選択成分は $v'_0,v'_c$ のいずれかに $(2/\alpha)^j$ を掛けたもの（$0\le j\le r$）。
二成分だけを同時近似する乗数に $\alpha^r$ を掛けると、これは法 $M$ で非零のままであり、
$$
 \rho_M(v'_I)\le \alpha^r M^{-1/2},\qquad
 \Lambda(v'_I)\ge(1/2-o(1))n^2\quad(r=32B).
$$
ここで $B=n^{o(1)}$ を使った。$G'=1$ にもかかわらず固定した射影の目標は破れる。
これは調和逆元に対する反例ではない。全成分と同じ高さ、巡回商、法 2 の位置、先頭の単元性を
一緒に使っても、抜き出した係数間の漸化式が障害になり得る。

## 4. 整数線形結合を許した $32B$ 成分への圧縮

実際の $A$ に戻る。以下で無作為に選ぶのは各測定用の整数行だけである。
$$
 H=2n^3L,\quad P=16n^4,\quad \mathcal B=\{0,\ldots,H-1\}^d .
$$
独立一様な $h_i\in\mathcal B$ を $r\ge 3$ 本取り、$x_i=h_i v$ とする。
次の上下界が同時に成立しない割合は高々
$$
 q^{-r}+(6/n)^r+\frac{P^2}{r-1}(6/P)^r+n^{-r}.
$$
$$
 \boxed{\frac{1}{nP^2}\min\{M^{-1/r},e/M\}
        \le\rho_M(x)\le\min\{M^{-1/r},Pe/M\}.}                \tag{6}
$$
特に $r=32B$ では、例外を除き
$$
 \Lambda(x)=\max\{(\log M)/r,\log(M/e)\}+O(\log n)
 =\max\{(\log M)/r,\log C\}+O(n).
$$
$(\log M)/r=(1/32+o(1))Q$ なので、所要の $31/384$ では全成分と同じ精度まで戻せる。
実際の $\log C$ を小さくするのは依然別の問題である。

**一つの整数値の確率。** $a_i=h_i w$ と置く。この節の $a_i$ は深さではない。
$|a_i|\le Pe$ で、任意の $b$ に対し
$$
 \Pr(a_i=b)\le \Pr(a_i\equiv b\bmod e)\le 2/e.              \tag{7}
$$
実際、$h\mapsto hw\bmod e$ は全射で、$D$ の行格子を核に含む。
各剰余は行格子の $R/e$ 個の剰余類からなる。一つの類で $\mathcal B$ に入る点に
$[0,1)^d D$ を足した平行多面体は互いに内部が交わらず、各体積 $R$、
全体は辺 $H+2H_0$ の箱に入る。従って確率は
$(1+2H_0/H)^d/e\le 2/e$ 以下。

$w_0$ は $q$ 進単元で $q\mid H$ だから、全 $a_i$ が $q$ の倍数となる確率は $q^{-r}$。
$e\ge L/8\ge n$ なので、全て $|a_i|<e/n$ の確率は (7) より $(6/n)^r$ 以下。
全零を除き $g=\gcd_i a_i>P^2$ となる確率は
$$
 \sum_{P^2<m\le Pe}(6P/m)^r\le\frac{P^2}{r-1}(6/P)^r .
$$
実際、各 $m$ について倍数の個数は $1+2Pe/m$ 以下。これら三つの例外を除く。

**全乗数を二次元で扱う。** $\delta=\min(M^{-1/r},e/M)/(nP^2)$ とし、
$1\le j<M$ に対し $k=j/e\bmod M$ とする。
$\max_i|jx_i|_M<\delta M$ なら $b_i$ を $ka_i$ の絶対最小剰余として、
全点 $(a_i,b_i)$ が次の格子と箱の共通部分にある。
$$
 \mathcal L_k=\{(u,z)\in\mathbb Z^2:z\equiv ku\bmod M\},\qquad
 \mathcal R=[-Pe,Pe]\times[-\delta M,\delta M].
$$

* 共通部分が一次元なら、ある $a_i$ は $q$ 進単元なので $b_i\ne0$。
  全点が $b_i=\lambda a_i$ を満たし、$0\ne\lambda g\in\mathbb Z$ である。
  よって $\max|b_i|\ge e/(nP^2)$ で矛盾。
* 二次元なら共通部分の点数は $36Pe\delta$ 以下。実際、共通部分の独立な二点の張る格子の
  $\mathcal L_k$ での指数を $m$ とすると、各剰余類でその二点の基本平行四辺形を付けて
  $3\mathcal R$ 内に詰められる。面積は一つ $mM$、類は $m$ 個。
  (7) によって、固定した $k$ で全 $r$ 点が入る確率は $(72P\delta)^r$ 以下。
  全 $k$ で和を取っても $M(72P\delta)^r\le n^{-r}$。

これで下界が出た。上界は体積と乗数 $e\bmod M$ である。□

この計算では $C$ が巨大な場合にも (6) は成り立つ。その場合は全ての測定で $e\bmod M$ が
小さな剰余を作る。測定行の選択で調和入力に固有の障害を取り除いたとは言えない。
また $h_i$ は全係数を使うので、前稿のように $r$ 係数だけ読み出す計算量の節約はない。

## 5. 次の帰着。小さい係数での合同をいくつ許せるか

まず全成分を使い、任意の $N=q^s$ について
$S_N=\{hv\bmod N:h\in\mathcal B\}$ と置く。すると
$$
 \frac{\min(e,N)}{2(1+2P)}\le |S_N|\le\min(N,1+2Pe).           \tag{8}
$$
実際 $hw$ は区間 $[-Pe,Pe]$ にあり、(7) により少なくとも $e/2$ 通り。
一つの剰余に落ちる整数は $1+2Pe/N$ 個以下である。
$e$ は法 $N$ の単元なので結論を得る。
従って $\beta=31/384$、$s=t-\lfloor\beta t/B\rfloor$ で
$$
 \log(N/|S_N|)=(\log C-\beta Q)_+ +o(Q).
$$
これは全成分での閾値の意味を特定する式である。$\log R-\log M=O(n)$、
$\log M\sim n^2$、$B=n^{o(1)}$ を使った。

**係数と精度を同時に切る十分条件。** ここからは $s$ を取り直す。
$$
 k=d-\lceil\beta d/B\rceil,\quad s=t-\lfloor\beta t/(2B)\rfloor,
 \quad N=q^s,\quad U=\lceil L/n^3\rceil,\quad
 z=(v_0,\ldots,v_{k-1})^{\mathsf T}\bmod N .
$$
次の一つの個数評価で十分である。
$$
 \boxed{\log Z=o(Q),\qquad
 Z=\#\{h\in\mathbb Z^k:\|h\|_\infty<U,\ hz\equiv0\pmod N\}.}       \tag{9}
$$
$z$ は $A$ を $\Phi_n$ で還元し、法 $q$ の単元定数の逆から
$u\mapsto u(2-au)$ で精度 $s$ まで上げて指定できる。
(9) の入力に $R,F'(0),e,C$、消滅素数や深さは使わず、上位 $t-s$ 桁を求める必要もない。
逆元の計算途中では全成分を使ってよい。

**証明。** $h\in\{0,\ldots,U-1\}^k$ の同じ像を持つ組で、一つの元との差を取れば
全て (9) に入る。よって像は $U^k/Z$ 個以上。一方、$e$ を掛けると絶対値 $8kUe/L$
以下の整数の剰余だから
$$
 \frac{U^k}Z\le1+16kUe/L,\qquad
 \log C\le \log R-k\log U+\log Z+O(\log n)
          =(\beta+o(1))Q+\log Z.                             \tag{10}
$$
ここで $\log N-k\log U=(\beta/2+o(1))Q$ であり、箱の大きさだけから衝突を強制される領域を外している。
(9) は全成分での (8) より強い条件になり得る。短い行が一つ見つかっても (9) の反例ではない。
例えばそれらの有理線形包の次元が $o(n/B)$ であれば、独立な座標への射影により
$Z\le(2U-1)^{o(n/B)}$ となり十分である。

これで (1),(3) より $\Lambda(v)\le(31/384+o(1))Q$、
$\max(2V,\log G)\le(31/192+o(1))Q$ となる。
[孤立点の稿 (2a)](harmonic-isolated-contact.md) と
[#897 §5](https://github.com/porarrirr/yamamura-conjecture/blob/7976cf259c6cfd41d958361c323be35058cc4b31/research/strategies/fully-split-surplus.md)
を使うと、$1/6-31/192=1/192$ だけ孤立点または非孤立の突出に残る。
**未証明なのは実際の $z$ に対する (9)**。またこの含意は元の固定 $32B$ 添字の
$\Lambda(v_I)$ の上界を経由しない。突出 $J'$ の制御と奇付値の存在も別に残る。

## 6. 独立検算

[専用コード](../../Yamamura/Research/check_harmonic_global_distance.py) は他稿の検算を読み込まない。
共有チェックアウトの基点は `7c12a35fdcd95a64bdbac136c041daa0c4b8450b`。
Darwin arm64、Python 3.14.5、python-flint 0.9.0（FLINT 3.6.0）、uv 0.13.5 で実行。
所要 37.55 秒、最大常駐メモリ 97,124,352 バイト。

~~~sh
uv run --no-project --offline --with python-flint==0.9.0 /usr/bin/time -l python -B -u Yamamura/Research/check_harmonic_global_distance.py --max-q 13 --lll-max 11
~~~

$3\le q\le13$ の全奇素数について整数乗法行列の行列式と有理数の連立方程式から $R,e,w$ を計算。
トレースから $F'(0)$ を作り、全て $C=G=1$。各 $q$ で $p\le20000$ の全 2,262 素数の
$\gcd(A,\Phi_n)\bmod p$ の次数を検査し、正次数は $q=3$ で 1 件、他は 0 件。
乗数 $e$ と $e(M+1)/2$ の合同、$R\le e^K$ も照合した。

$q\le11$ では法 $M$ を分割せず、一回の LLL で $Tx=0\bmod M$ かつ $|\det T|=M$ の
整数行列を探し、両条件を再検査した。最大絶対値行和を $W$ として
$\Lambda(x)\le\log W$ は $j x$ の非零最小剰余列に $T$ を掛ければ分かる。
固定添字は $\min(32B,d)$ 個。線形結合は §4 の箱で種 $870000+q$ の Python `Random` による
$32B$ 行を一組ずつ使った。両列とも $W$ のビット数であり、最小距離そのものの測定ではない。

| $q$ | $K$ | $t$ | $R$ のビット数 | 固定添字 | 線形結合 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 7 | 35 | 68 | 11 | 6 |
| 5 | 16 | 283 | 693 | 36 | 25 |
| 7 | 24 | 1042 | 2998 | 74 | 52 |
| 11 | 45 | 5444 | 19009 | 300 | 300 |
| 13 | 58 | 10243 | 38151 | ― | ― |

* $q=3$ の固定添字以外の検査では $\log W<31Q/384$ を整数比較
  $W^{384B}<(2718/1000)^{31n^2}$ で確認。失敗した一例で逆の不等式は主張しない。
  線形結合の場合 (1) の $8q$ はそのまま使えず、(6) の上界 $Pe/M$ を使う。
* (9) について $q=3,5,7$ の $(k,s)=(5,34),(18,272),(40,1021)$ で $Z=1$。
  合同格子の行基底を $T$ とし、$T^{-1}$ の最大絶対値列和を $J$ とすると
  $(U-1)J<1$ であった。従って該当する $hT^{-1}$ は絶対値 1 未満の整数列となる。
* 人工入力では、$q=3,5,7$ の $L+1+2q\zeta^q$ で $R=e^q$ と (3) の直線が最小になる条件を確認。
  §3 の例では $q=5,7,11,13$ で $r=q$ とし、二次元の格子から一つの乗数を構成。
  $\lfloor\log_2(M/\max|jx_i|_M)\rfloor$ は順に 155、962、7773、15773。
* $q=3$ の小行列と法の 80 組で全乗数を調べ、(2) の閾値未満 422 件と法 2 の位置を検査。
  $M=9,25,27,49$ の全非零 $k$、箱の整数半幅 $1\le E\le2M,1\le F\le M/2$ について
  §4 の長方形で一次元 18,480 件、二次元 124,784 件を検査した。
  二行二列の小行列と法 90 組では (8) の区間と像の個数の比較を全列挙した。

残余範囲の有限検査、Lean 形式化、全体ビルド、証明グラフの変更は行っていない。
