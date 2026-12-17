# 第3帯域で周期の3分の1を残す

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)・
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)。
[ThirdBandCubicTrace.lean](../../Yamamura/Research/ThirdBandCubicTrace.lean)
で有限体判定と対称群への接続を検証した。以下の素数分布に関する主張は紙上の証明候補である。

## 1. 有限体での判定

$p>13$ を素数とし、$A,B$ を $Z^2+3Z+12$ の根、$U_j=A^j+B^j$ とする。
整数列 $U_0=2,\ U_1=-3,\ U_{j+2}=-3U_{j+1}-12U_j$ が `lucas3` である。
$h$ が $p-1$ の倍数で、法 $p$ で $U_h=-1$ とする。
$A^h B^h=12^h=1$ より $A^h,B^h$ は異なる原始3乗根である。
$n=1+hu$ かつ $3\nmid u$ とすると、$x=A^{hu},y=B^{hu}$ に対して
$x+y=-1,\ xy=1$。$Ax+By,Ay+Bx$ の和は 3、積は $-27$ だから
$$
 U_n^2-3U_n-27=0,\qquad
 3(2^n+1)=9,\qquad 11(6^n+2^n-U_n)=11(8-U_n)\pmod p .
$$

従って二次式の両方の根 $t$ で $11(8-t)$ が法 $p$ で非平方なら、
$n=m^2,\ m\ge3$ が奇数、$3p^e\le n<4p^e,\ e\ge1$ で判別式が非平方になる。
さらに $3h\mid p^2-1$ なら $np^{2j}$ も同じ形のずれを持ち、全ての $mp^j$ で対称群まで従う。
これは `trace`、`detects`、`tower` で検証した。
第3帯域から判別式への接続には [#905 の Band3Inert.lean](https://github.com/porarrirr/yamamura-conjecture/blob/fd73d53a25b5bdaff17ecb67034ec599f463fe66/Yamamura/Research/Band3Inert.lean)
を同一の blob `afc36f4eaca7516215721309e1cf74a7c089656f` で収録した。

`example23` は $m=2\,568\,543=3\cdot856\,181,\ p=23,\ e=9,\ h=176,\ u=37\,485\,301\,948$
から全ての $j\ge0$ を検証した。$m^2$ は二進第3四分位にある。$p>3$ のとき
$(p^2-1)/2$ は 3 の倍数なので、$3\mid m$ では
[#947](https://github.com/porarrirr/yamamura-conjecture/pull/947) の半周期の式 $m^2=p^i+u(p^2-1)/2$ は使えない。
この例自体は第2帯域で $11^{12}$ が検出する。上の定数 9 は第3帯域の素数における
スカラーの式の値で、同じ素数が同時に第2帯域にあるという意味ではない。

## 2. 固定した奇素数 ℓ での主張（以下は紙上の候補）

任意の固定奇素数 $\ell$ と非負整数 $a$ を取る。$P=(\log X)^{1/3}$、$L=\log P$ とする。
十分大きな $X$、指定された奇数 $X\le m\le1.01X$、$n=m^2$ に対し、
$n$ の正の約数の集合 $D$ を選ぶ。各 $d\in D$ について
$$
 d\equiv1\pmod{8\ell^a},\qquad
 d\equiv1\pmod3\quad(\ell\ne3\text{ のときのみ}),\qquad
 i_d=(d-1)/\ell^a\bmod\ell .
$$
$\ell,a$ に依存する定数 $0<\theta<1/10,\ \kappa>0$ があり、
$$
 E(D)=\sum_{\substack{P^\theta<q\le P^{1-\theta}\\q\ {\rm prime}\\
                       \exists d\in D:\ q\nmid d-1}}\frac1q <\kappa
$$
なら次の結論を得る。

* $\ell\ge5$ なら、各非零ラベル $i\in\mathbb F_\ell^\times$ の符号を任意に指定できる。
  $\ell=3$ なら二つの非零ラベルに同じ符号を指定できる。零ラベルは常に正とする。
* 各指定について $(P,2P]$ に $\gg_{\ell,a} P/L^4$ 個の素数 $p$ が存在し、
  ある $e\ge1$ で $3p^e\le n<4p^e$、$p-1\mid d-1$ が全 $d\in D$ に対して成立する。
  さらに同じ $A_n=\operatorname{lcm}(1,\ldots,n)F_n$ から作る各
  $V_d=\prod_{j\mid d,\ j>1}\operatorname{Res}(\Phi_j,A_n)$ は法 $p$ で非零で、
  二次指標が $i_d$ に指定した符号になる。

特に $D=\{n\},\ \ell=3,\ a=v_3(n-1)$ では、付値 $a$ を固定するごとに
**$v_2(n-1)$ の上限なし**で指定根を判定できる。$3\mid m$ のときは常に $a=0$。
$q$ の欠落については依然として仮定がある。$\ell\ge5$ で異なる非零ラベルを選べば対応する
$V_d$ は有理平方類として独立である。実際、非空な積のうち一列だけを負にできる。

例えば $m=r^f$、$r$ は素数、$r\equiv1\bmod24$、$v_\ell(r-1)=a\ge1$、
$2f<\ell$ とする。$D=\{r^j:1\le j\le2f\}$ のラベルは
$j(r-1)/\ell^a\bmod\ell$ で相異なる。欠落の条件は $r-1$ だけで確認できる。
隣接する $V_d$ の比を取る三角変換により個々の全 $2f$ 導手も独立になる。
素数根と素数冪根の両方を含む。
[#949](https://github.com/porarrirr/yamamura-conjecture/pull/949) とは指標の出所が異なり、
ここでは全列で $2^d=2$ となる素数だけを使う。
[#924](https://github.com/porarrirr/yamamura-conjecture/pull/924) の平均評価とも異なり、
入力ごとの合同条件を課す。

## 3. 平方類を分ける奇付値

ここから $A,B$ は標数零の根である。原始 $\ell$ 乗根 $\zeta$ を固定し、
$i\in\mathbb F_\ell$ に対し
$$
 \beta_i=11(8-A\zeta^i-B\zeta^{-i}),\qquad
 W_\ell=(6^\ell+2^\ell-U_\ell)/11 .
$$
$\beta_0=121$。恒等式
$8-Az-B/z=(2-Az)(2-B/z)/2$ から
$\prod_{i=1}^{\ell-1}\beta_i=11^{\ell-1}W_\ell$ を得る。
これは $W_\ell=\operatorname{Res}(G_\ell,2X^2+3X+6)$、$G_d=1+X+\cdots+X^{d-1}$
という整数恒等式でもある。

### ℓ が 5 以上の場合

$U_2,U_3\equiv1\bmod8$ で、漸化式より全 $j\ge2$ でも同じ。従って $W_\ell\equiv5\bmod8$。
次のように $r\nmid 2\cdot3\cdot11\cdot13\cdot\ell$ で $v_r(W_\ell)$ が奇数となる素数 $r$ を取れる。

* 3 では二次式が $2X^2$ となる。13 では唯一の根 9 の位数が 3。
  法 $\ell$ では $G_\ell=(X-1)^{\ell-1}$ で、二次式の 1 での値は 11 である。
* 法 11 では根が 1 と 3 で、後者の位数は 5。従って $\ell=5,11$ 以外では 11 は割らない。
  $W_5=781=11\cdot71$、$W_{11}=33\,134\,893=11\cdot199\cdot15\,137$ ではそれぞれ 71、199 を取る。
* $r=5$ は起きない。$\ell\ne5$ のとき位数 $\ell$ の根は $\mathbb F_{25}^\times$ に存在しない。
  よって $r\ge7$ である。

$F=\mathbb Q(\sqrt{-39},\zeta)$ は $r$ で不分岐である。
$r$ 上の任意の素イデアルで $\zeta^i$ は互いに異なり、$8-Az-B/z$ は零点を高々二つしか持たない。
従って正の付値を持つ $\beta_i$ は高々二つで、付値の和が奇数なので **奇付値のものはちょうど一つ**。
平方因子の重複や二根の同時消滅を除外する必要はない。
$\mathbb Q(\sqrt{-39})$ は 3 と 13 の双方で分岐し、$\mathbb Q(\zeta)$ に含まれない。
$A,B$ を固定する共役で各非零添字へ移すと、全ての $\beta_i$ に個別の奇付値が得られる。
この独立性は $r$ で不分岐な拡大に移しても残る。

### ℓ が 3 の場合

今度は $r=11$ とする。$W_3=13$ なので $\beta_1,\beta_2$ は 11 上でどちらも付値 1 で、
$\beta_1\beta_2=121\cdot13$ は $F$ で平方である。二つをまとめて符号指定する。


## 4. Frobenius の選択と指数の整合

$\mathcal R$ を $2\cdot3\cdot11\cdot13\cdot\ell W_\ell$ の素因数全体とする。
$C$ は $\mu_8,\mu_9,\mu_{\ell^{a+2}}$ と $s\in\mathcal R\setminus\{r\}$ での
$\mu_s$ を含む最小の円分体とする。$C$ は $F$ を含み、$r$ で不分岐である。
$C$ の自己同型を次の冪指数 $c$ で指定する。

* $c\equiv3\bmod8$、$c\equiv-1+\ell^{a+1}\bmod \ell^{a+2}$。
* $\ell=3$ なら $c\equiv3\bmod13$。
  $\ell=13$ なら $c\equiv2\bmod9$。
  その他では $c\equiv4\bmod9,\ c\equiv2\bmod13$。
* まだ指定していない $s\in\mathcal R\setminus\{r\}$ では $c\equiv2\bmod s$。

この自己同型は $\sqrt{-39}=\sqrt{-3}\sqrt{13}$ を負に移す。実際 13 に対し
$3,-1$ は平方、2 は非平方である。従って $A,B$ を交換し、$\zeta$ を反転し、
各 $\beta_i$ を固定する。§3 により $C(\sqrt{\beta_i}:i\ne0)$ への延長では所望の符号を指定できる。
$\ell=3$ では $\sqrt{13}$ も固定するため両方の符号が同じになる。

次に $\mu_r$ を加える。$C(\mu_r)/C$ は次数 $r-1$ の巡回拡大である。
$r$ で不分岐な $C$ と $r$ で全分岐する $\mathbb Q(\mu_r)$ の交わりが自明だからである。
多重二次拡大との交わりは $C$ 上高々2次なので、指数 $c\bmod r$ の選択肢は
少なくとも $(r-1)/2>2$ 個ある。ここで $\pm1$ を避ける。得た体を $K_0$ とする。
$K_0$ は $F$ の自己同型が $\beta_i$ を置換するので $\mathbb Q$ 上 Galois である。

$R^\ell=A,\ S^\ell=B$ を満たす $R,S$ を取り、$K=K_0(R,S)$ とする。
2 上の素イデアルでは $A+B=-3$ と $AB=12$ より片方が単元でもう一方の付値が $2v(2)$ である。
$K_0$ の 2 での分岐指数は 2 冪であり、共役な素イデアルで両者を交換できる。
従って $A,B$ は $K_0^\times/K_0^{\times\ell}$ で独立である。
Kummer 理論により $R,S$ の二つの位相を自由に選べる。$K$ も $\mathbb Q$ 上 Galois で、
分岐は $\mathcal R$ 内に限られる。これは二次式、二項式の判別式と §3 の積から従う。

選んだ自己同型を $\sigma R=\zeta^b S,\ \sigma S=\zeta^{b'}R$ となるように延長する。
$\eta=(c^2-1)/\ell^{a+1}\bmod\ell=-2\bmod\ell$ とし、$b'-b=\eta$ を課すと
$\sigma^2R=\zeta^\eta R,\ \sigma^2S=\zeta^{-\eta}S$ となる。

### 巡回部分群の生成元の取り替え

Frobenius が $\langle\sigma\rangle$ の生成元と共役な素数 $p$ を使う。
上の素イデアルを選んで Frobenius を $\sigma^v$ とする。$v$ は奇数で $\ell\nmid v$ である。
これは $c$ の法 $\ell^{a+2}$ での位数が $2\ell$ であることから従う。
$\beta_i$ の平方根に対する符号は保存され、
$$
 v_\ell(p+1)=a+1,\quad
 (p^2-1)/\ell^{a+1}\equiv v\eta\pmod\ell,\quad
 A^{(p^2-1)/\ell}\equiv\zeta^{v\eta},\quad
 B^{(p^2-1)/\ell}\equiv\zeta^{-v\eta}
$$
となる。最後の二式は $R^{p^2-1},S^{p^2-1}$ を計算すればよい。
また $v_2(p^2-1)=3$、$\ell\ne3$ なら $v_3(p^2-1)=1$。
$\mathcal R$ の $2,3,\ell$ 以外の素数は $p^2-1$ を割らない。
いずれも生成元に変えても各法での位数が変わらないためである。

$h=(p^2-1)/\ell$ と置く。§5 で $h\mid d-1$ を満たす素数を確保する。
$u=(d-1)/h$ とすれば
$$
 u v\eta\equiv (d-1)/\ell^a=i_d\pmod\ell,\qquad
 A^d=A\zeta^{i_d},\quad B^d=B\zeta^{-i_d}\pmod{\mathfrak p}.
$$
特に生成元の変更による二つの $v$ は商を取ると相殺する。$p-1\mid h$ より
$6^d=6$、$2^d=2$ だから、$11(6^d+2^d-U_d)=\beta_{i_d}$ となる。
Frobenius が $\sqrt{\beta_{i_d}}$ に掛ける符号がその二次指標に等しい。
$\ell=3$ では $U_h=\zeta^{v\eta}+\zeta^{-v\eta}=-1$ となり §1 の仮定も得る。

$G_d=\sum_{j<d} X^j$ として、
$6H_3=X(2X^2+3X+6)$、$G_d(0)=1$、$d-1$ は偶数なので、
$\operatorname{Res}(G_d,A_n)$ と $11(6^d+2^d-U_d)$ は法 $p$ で同じ平方類を持つ。
ここは [#953 §1](https://github.com/porarrirr/yamamura-conjecture/blob/9fff63e104ff50bade2280020fcdaabda796f7ed/research/strategies/all-band-conductor.md)
の一般式と main の `eleven_mul_resultant_geomPoly_quad3_int` の組合せである。
$d=n$ ならこの積は実際の判別式と同じ有理平方類を持つ。


## 5. 同時に使える素数の下界

ここは [#948 §4](https://github.com/porarrirr/yamamura-conjecture/blob/71678e60aa57b4772b832335f75da82473d4567e/research/strategies/rational-square-periods.md)
の固定体の重み付き評価 (3),(4) と、
[#947 §2.2](https://github.com/porarrirr/yamamura-conjecture/blob/037aaf43e34883c78a3c96ab96c66ab2c9dd1bb4/research/strategies/neutral-third-band.md)
の隣り合う整数の篩を併用する。両者は紙上の証明候補であり、この部分の検証にはそれらの確認も必要である。

$J=\log(X^2/(7/2))$ とし、$J/\log y$ が整数に $1/(100 L)$ 以内まで近いときだけ正になる
#948 の周期化した重み $W(y)\in[0,1]$ を使う。平均を $\gamma\asymp1/L$ とする。
$W(p)>0$ ならある $e>0$ で $|J-e\log p|<0.02$、従って全区間の根が共通の第3帯域に入る。
#948 で $5/2$ を $7/2$ に変えても位相の微分評価と周波数域は変わらない。
$\mathcal C$ を §4 の生成元の共役類の和とし、$\delta=|\mathcal C|/[K:\mathbb Q]>0$。
固定体であることと生成元の変更に対する不変性により、ある $\nu>0$、任意の固定 $A_0>0$ で使用する評価は
$$
 \sum_{\substack{t\le P^\nu\\(t,\prod_{s\in\mathcal R}s)=1}}
 \max_{(b,t)=1}\left|\sum_{\substack{P<p\le2P\\p\equiv b\bmod t\\
   {\rm Frob}_p\in\mathcal C}} W(p)\log p
      -\frac{\delta\gamma P}{\varphi(t)}\right|
 \ll_{A_0,K} P/L^{A_0}.
$$
整数の任意の一剰余では $t\le P^{1-\epsilon}$ の範囲で重みの和が
$\gamma P/t+O_\epsilon(P^{1-\nu_\epsilon}/t)$ である。
非零周波数の評価も含めたこの二つの入力が必要で、通常の無重み Chebotarev だけでは足りない。

§4 で固定した $\mathcal R$ の素因数をそれぞれ $p-1,p+1$ から全て除き、残りを $U,V$ とする。
除く因子は定数で、$1<U,V<P$、$(U,V)=1$ となる。従って
$$
 h=8\ell^a\cdot c_3 UV,\qquad c_3=1\ (\ell=3),\quad c_3=3\ (\ell\ne3).
$$
$z=P^\theta$ とし、$\mathcal R$ の外で $s\le z$ なる素数を $UV$ から除く。
各 $s$ で二つの既約類を除くため生存積は
$\prod_s (1-2/(s-1))\asymp_K(\theta L)^{-2}$。
#948 の定数倍の篩で $C_0\theta<\nu/4$ として重みは少なくとも
$c_K\gamma P/(\theta^2 L^3)$ 残る。$c_K>0$ は $\theta$ に依存しない。
各法の $2^{\omega(t)}$ 個の剰余は $L^B$ 個まで上の評価を使い、これを超えれば
一剰余あたり $O(PL^2/t)$ と $\sum_{t\le P}4^{\omega(t)}/t\ll L^4$ を使う。
後者は篩係数の $O(1+\log L)$ を除いて $O(PL^{6-B})$ で、$B,A_0$ を順に大きく取れる。

* $UV$ の平方因子は $p\pm1$ への平方の整除を数えて $O(P/z+\sqrt P)$ の損失で除ける。
* $U$ または $V$ に $P^{1-\theta}$ より大きな素因数があれば、その整数自体が素数である。
  各場合に整数 $p$ から $z$ までの $0,1,-1$ と、それ以降 $P^\xi$ までの 0 および当該隣接項の一剰余を除く。
  $\mathcal R$ は除外する。$C_0\xi<1/4$ を固定して $\theta<\xi$ とすれば、上界篩は
  $O_K(\gamma P(\theta L)^{-3}(\theta/\xi)^2)$ となる。整数の誤差は $\epsilon=1/2$ と
  $\sum_{t\le P}3^{\omega(t)}/t\ll L^3$ で吸収できる。$\theta$ を十分小さく取れば主項の半分未満である。
* $E(D)$ に入る各 $q$ について $p\equiv\pm1\bmod q$ を除く。
  各剰余で $C_0\lambda<\theta/4$ として $P^\lambda$ まで三剰余を除く上界篩を使う。
  $q>P^\theta$ なので篩の法と互いに素で、結合法は $P^{1-\theta/2}$ 以下。
  損失は整数の評価から $O_{K,\theta}(\gamma P/(qL^3))$ である。

$\kappa$ を最後に小さく選ぶと $\gg_{\ell,a}P/L^4$ 個が残る。
平方自由の $UV$ は全ての $d-1$ を割り、§2 の合同条件から $h\mid d-1$ が従う。
符号指定の数は固定されているので定数は共通に取れる。これで §2 を得る。

## 6. 再現と残る問題

`python3 Yamamura/Research/check_third_band_cubic_trace.py` （Python 3.12.16、標準ライブラリ）で再現する。

* $13<p\le5000,\ p\equiv2\bmod3$ で $h=(p^2-1)/3$ とし、§1 の条件を満たす52素数の
  $0\le u<12$ の624件を検査した。Lucas の倍加法と二次多項式を法とする直接のべき乗を比較した。
* $\ell=5,7,11,13$ に対し $X=5\cdot2^{7000}$、$f=(\ell-1)/2$ として、
  それぞれ $X\le m=q^f<1.005 X$ を一つずつ構成した。全て2,108桁の奇数で $m^2$ は厳密な二進第3四分位にある。
  表の各 $p$ は $v_\ell(p+1)=2$ で、$q\equiv1+\ell\bmod\ell^2$、
  $q\equiv1\bmod (p^2-1)/\ell^2$ を同時に課した。
  $q$ の素数性は仮定しない。$V_{q^j}$、$1\le j\le2f$ の符号行列の階数はそれぞれ 4,6,10,12。
  全ての成分で $2^{q^j}=2$ を直接確認した。表の発見には 24,000,000 以下の候補から共通の帯域で
  階数を増やす行を選び、再検査では素数性、帯域、実際の指数の計算と階数だけを使う。
  これは選んだ行による独立性の検証であり、全符号を一つの素数に指定する漸近主張の検証ではない。

§2 の仮定は例えば固定した $\ell,a$ に対して $m^2-1$ の $\ell$ 進付値を指定し、
範囲内の全 $q$ に $m\equiv1\bmod q$ を課して実現できる。法の対数は $O(P)=o(\log X)$ なので
区間に奇数解がある。$a=0$ では $m\equiv0\bmod\ell$、$\ell\ne3$ ではさらに $m\equiv1\bmod3$ とすればよい。
一般の残余根では $E(\{m^2\})$ が小さい保証がなく、$\ell,a$ に関する一様な下界も示していない。
従って全ての残余根での非平方性は未解決である。

### 補足検算　同じ素数冪根で全ての符号列を実現する

より強い有限例を同じスクリプトの `all_words` で検査する。
各行では根 $m$ と次数 $n$ を固定し、**素数 $p$ 一つ**で一列の符号指定を実現する。

| $\ell$ | 素数 $q$ の桁数 | $m$ | $m$ の桁数 | $n$ の全導手 | 確認した符号列 |
| --- | ---: | --- | ---: | --- | ---: |
| 5 | 1,054 | $q^2$ | 2,108 | $q,q^2,q^3,q^4$ | 16/16 |
| 7 | 1,406 | $q^3$ | 4,216 | $q,q^2,\ldots,q^6$ | 64/64 |

$X=5\cdot2^t$ で $t=7000,14000$ とし、区間 $X\le m<1.005X$ に共通の第3帯域を使う。
探索では $p\equiv-1\bmod 2\ell^2$ の素数をそれぞれ $10^7,230\,000\,000$ 以下で探し、
$v_\ell(p+1)=2,\ v_2(p^2-1)=3,\ v_3(p^2-1)=1$ かつ $-39$ が法 $p$ で非平方な場合に、
短い指数 $1+h((h/\ell)^{-1}j\bmod\ell)$ で表を作った。$h=(p^2-1)/\ell$ である。
再検査に探索や対数近似の正しさは必要ない。表の素数性は試し割り、帯域は整数の大小で確認し、
各 $d=q^j$ で実際の指数を二次多項式の剰余環で計算する。全ての $p,d$ で $2^d=2$ である。
$V_1=1$ から始めて隣り合う符号を掛け、$R_{q^j}$ の全符号列を集合として照合した。

$q$ は表の全 $p$ で $q\equiv1\bmod (p^2-1)/\ell^2$、かつ $q\equiv1+\ell\bmod\ell^2$、
$q\equiv1\bmod 2^k$ となるように取った。$k$ は順に 2000,2390。
$q^f\ge X$ となる最初の候補を添字 0 として、$f=(\ell-1)/2$ のときの添字 68,154 を使う。
候補探索には GMP の確率的素数判定を用いたが、再検査ではそれぞれ $b=47,137$ に対し
$$
 b^{(q-1)/2}\equiv-1\bmod q,\qquad 1<q<2^{2k}
$$
を確認する。任意の素因数 $r$ に対し $b$ の法 $r$ での位数は $q-1$ を割り、
$(q-1)/2$ を割らないので $2^k\mid r-1$。従って $r>\sqrt q$ であり $q$ は素数である。
この証明書と全列の照合は Python で検算したもので、Lean での検証は §1 に限る。
