# 実際の導手終結式を割る小素数と、先頭桁で決まる導手の上限

[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の合成数根を対象とする。
奇数 $n$ と $1<d\mid n$ に対し
$L_n=\operatorname{lcm}(1,\ldots,n)$、
$A_n=L_n(1+\sum_{j=1}^n X^j/j)$、
$R_d(n)=\operatorname{Res}(\Phi_d,A_n)$、
$V_n=\prod_{1<d\mid n}R_d(n)$ と書く。
導手を変えても $A_n$ は固定する。
[各因子の非消滅](../../Yamamura/Research/ActualBinaryResultant.lean)と
[奇付値から判別式への接続](../../Yamamura/Research/TruncatedLogConductorProduct.lean)は main にある。

## 1. 整数終結式から相対位数の上限へ（Lean）

[ActualRelativeDegree](../../Yamamura/Research/ActualRelativeDegree.lean) の
`actual_relative_degree` では $d\mid n$ も $n$ の奇性も不要。
$d>1$ は奇数、$p\le n$ は $d$ と互いに素な素数とし、
$p^e\le n<p^{e+1}$、$b=\lfloor n/p^e\rfloor$ と置く。
$r>1$ は $d$ のすべての素因数を含む任意の約数とする。
$F=\operatorname{ord}_d(p)$、$g=\operatorname{ord}_r(p)$ とすると

$$
p\mid R_d(n)\ \Longrightarrow\quad
F=wg,\quad d=Dw,\quad r\mid D,\quad D\mid p^g-1,\quad
Fw\le 2b .
$$

特に $p^eFw\le 2n$。付値の偶奇は仮定しない。

1. [#986](https://github.com/porarrirr/yamamura-conjecture/pull/986) の因子抽出を使う。
   法 $p$ で $A_n$ は非零定数倍を除いて $H_b(X)^{p^e}$、
   $H_b=\sum_{j=1}^bX^j/j$。モニックな $\Phi_d$ に対し次数落ちを処理すると、
   $p\mid R_d$ から $\Phi_d$ と $H_b/X$ の共通既約因子 $Q$ を得る。
   ここまで $p\mid d$ も許すので $b=1$ は全導手を排除する。
   $p\nmid d$ なら $\deg Q=F<b$。
2. `strip_order` では奇素数ごとの指数持ち上げにより
   $F\mid ga\iff d\mid (p^g-1)a$。
   $a=d/r$ と $a=w=F/g$ を順に使い、上記の $D$ を得る。
   $r\mid D$ かつ $D\mid p^g-1$ なので $\operatorname{ord}_D(p)=g$。
3. `descend_factor` では $Q$ の根 $x$ をその剰余体に取る。
   $x^w$ は位数 $D$、最小多項式 $M$ は次数 $g$ で、分離的かつ $X$ と互いに素。
   $Q\mid M(X^w)$ と次数の一致から $M(X^w)\mid H_b$。
   [#1005](https://github.com/porarrirr/yamamura-conjecture/pull/1005) と同じ
   [行ごとの評価](../../Yamamura/Research/HarmonicFibreDegree.lean)を倍率 1、長さ $b$ で使い、
   $w^2\deg M=Fw\le2b$ を得る。

## 2. 共通符号を与える冪と全付値（Lean）

[SmallPrimeConductor](../../Yamamura/Research/SmallPrimeConductor.lean) の
`conductor_cut` で $q=p^k$, $k\ge1$ とする。
$d$ の全素因数 $\ell$ で **同じ** $\sigma\in\{1,-1\}$ に対し
$q\equiv\sigma\bmod\ell$ と仮定する。このとき $p\nmid d$ は自動的に成立する。
$p\le n$ かつ $p\mid R_d(n)$ なら

$$
2d^2<q^2b<q^2p,\qquad q\le n\ \Longrightarrow\ 3d<n .
$$

実際、$F<b<p$ より $p$ は奇数。$r=\gcd(d,q-\sigma)$ で第1節を使う。
正符号なら $g\mid k$ から $D\mid q-1$。
負符号なら $g\mid 2k$、$D\mid q^2-1$、$\gcd(D,q-1)=1$ なので
$D\mid q+1$ かつ $g\ge2$。どちらでも $D$ は奇数で $D\ge3$。
従って $2D<qg$、$4D^2<q^2g$、$3D<2q$ を得る。
二つ目と $gw^2\le2b$ から $2d^2<q^2b$。
$q\le n$ なら $q\le p^e$。$w=1$ なら $3d<2q\le n$、
奇数 $w\ge3$ なら $6d\le2Dw^2<qgw^2\le2n$。

$n$ が奇数で全素因数について共通符号が成り立つ場合、`valuation_low` により
任意の $B\ge q^2b$ に対して

$$
 v_p(V_n)=v_p\left(\prod_{\substack{1<d\mid n\\2d^2<B}} R_d(n)\right).
$$

$q^2\le n$ なら `cutoff_le` により $B=n$ を使える。$n=m^2$、奇数 $m\ge3$ のとき、
右辺が奇数なら `symmetric_of_low` は $\operatorname{Gal}(F_n/\mathbf Q)\simeq S_n$ を与える。
また $n=3^a$ なら $p\ne3$ に対し $k=1$ でよく、$p=3$ は $b=1$。
`ternary_cut` は $d=n,n/3$ のうち $d>1$ の各因子で **全ての** $p\le n$ を排除する。
[#988](https://github.com/porarrirr/yamamura-conjecture/pull/988) の三冪の奇付値の議論と関連する。

## 3. 指数を動かすときの有限判定（紙上）

$S$ は奇素数の有限集合、$p$ は $S$ に属さない奇素数、
$m=\prod_{\ell\in S}\ell^{a_\ell}$、$n=m^2$ とする。各指数は正とする。
$S$ の全素数で同符号を与える $q=p^k$ を一つ固定できる。
例えば $k$ を $\ell-1$ の公倍数に取ればよい。
$s\ge1$ を固定し、$e\ge s$ とする。$u=\lfloor n/p^{e-s+1}\rfloor$ は
先頭 $s$ 桁からなる整数で、$b=\lfloor u/p^{s-1}\rfloor$ である。

第2節より $S$ 上の $1<d$ で $2d^2<q^2b$ のものだけを列挙し、
そのうち $d\mid n$ のものを使う。各指数が十分大きければこの最後の条件は消える。
法 $p^s$ で $L_n/p^e$ は単元であり、次が成立する。

$$
 \frac{A_n(X)}{L_n/p^e}\equiv
 P_u(X^{p^{e-s+1}}),\qquad
 P_u(Y)=\sum_{j=1}^u\frac{p^{s-1}}{j}Y^j .
$$

係数は $p$ 進整数として約分する。定数項は消え、分母が $p^{e-s+1}$ の倍数の項だけが残る。
$\gcd(p,d)=1$ なので $p^{e-s+1}$ 乗は原始 $d$ 乗根を置換する。
従って $\min(v_p(V_n),s)$ は上記の有限個の $\operatorname{Res}(\Phi_d,P_u)$ の積を
法 $p^s$ で見れば決まる。法 $p^s$ で零なら付値は **少なくとも** $s$ としか分からない。

## 4. 二素因数の例と整数検算（紙上・計算）

$m=3^a5^c$、$a,c\ge1$、$p=11$ とする。$11$ の符号は二つの素数で異なるので
$q=121$ を用いる。$e\ge2$。$2d^2<121^2b$ の範囲を **$d\mid n$ に制限する前に**
列挙し、法 11 で $\gcd(H_b/X,\Phi_d)$ の次数が正となる導手を求める。
$X^d-1$ は分離的で、$H_b/X$ に対する $X^d-1$ の剰余から共通根の個数が分かる。
位数が $d$ より小さい根の個数は $d/3,d/5,d/15$ で包除する。
計算結果に現れる 3 と 5 は全ての $n$ を割る。第1節で現れる $p^e$ 乗は零点集合を変えない。

| $b$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| 検査した導手数 | 9 | 9 | 11 | 11 | 11 | 11 | 12 | 12 | 13 | 13 |
| 導手（共通根の個数） | なし | 5(1) | 5(1) | 5(1) | 3(2), 5(1) | なし | 5(1) | なし | 5(2) | 3(2) |

法 11 の共通根の個数が $h$ なら、$A_n$ による乗法を $\mathbf Z[X]/(\Phi_d)$ 上で
表す行列は法 11 で核次元 $h$ を持つ。行基本変形を 11 進整数上に持ち上げると
$h$ 行を 11 の倍数にでき、行列式 $R_d(n)$ は $11^h$ の倍数となる。
従って $v_{11}(V_n)=1$ が可能なのは $b=2,3,4,7$ で導手 5 のみの場合。
法 121 で $3$ は位数 5 を持ち、$3,3^2,3^3,3^4$ は法 11 でも互いに異なる。
第3節の $s=2$ としてこの4点で $P_u$ の値を掛ける。積が法 121 で非零となる
先頭2桁 $u$ を **十進表記** で列挙すると次の同値を得る。

$$
 v_{11}(V_{m^2})=1\quad\Longleftrightarrow\quad
 u\in E=\{23,25\!:\!30,32\!:\!37,39\!:\!42,44\!:\!48,50\!:\!54,77,78,80\!:\!84,86,87\}.
$$

ここで $i\!:\!j$ は両端を含む整数区間。$|E|=36$。
この同値は付値 3 以上の奇数を分類しない。
11 の各帯域の既存解析（[#47](https://github.com/porarrirr/yamamura-conjecture/pull/47)、
[#400](https://github.com/porarrirr/yamamura-conjecture/pull/400) など）と重なる。
ここでは第2節から全導手を同時に落とせることの検算に用いた。

### 第3四分区間での相対密度

$a,c$ を整数長方形の格子点で一様に数え、両辺の長さを無限大にする。
$(\{\log_2 n\},\{\log_{11}n\})$ は単位正方形に一様分布する。
実際、非零の整数周波数 $(i,j)$ で $z=i/\log 2+j/\log 11\ne0$。
$2z\log 3$ と $2z\log 5$ が両方有理なら $\log 3/\log 5$ が有理になり矛盾する。
従って指数和の二つの等比数列のうち少なくとも一方の平均は 0 に収束する。
これは始点に一様で、三角多項式で矩形の指示関数を上下から積分誤差任意小に近似すればよい。

第3四分区間 $6\cdot2^h\le n<7\cdot2^h$ の条件は第1座標が
$[\log_2(3/2),\log_2(7/4))$ に入ること。$u$ の区間の第2座標での長さは
$\log_{11}((u+1)/u)$。従ってこの帯域内で $v_{11}(V_n)=1$ の相対密度は厳密に

$$
 \sum_{u\in E}\log_{11}\frac{u+1}{u}=0.350039113342\ldots .
$$

これはこの二素因数族の指数を数えた値である。第2帯域の全素数判定を通過した
残余根での密度や、一般の合成数根の密度は得ていない。

### 再現

リポジトリ直下で `python3 Yamamura/Research/check_small_prime_conductor.py`。
Python 3.12.16、標準ライブラリのみ。密度の近似表示以外は整数演算。
[検算スクリプト](../../Yamamura/Research/check_small_prime_conductor.py) は上の有限表に加え、
$1\le a,c\le10$ で上限を使わず全 14,300 件の $(n,d)$ を調べる。
上限で落ちる 13,290 件は全て非接触、全体で接触は 65 件。
この検算は導手を列挙する際に第2節の上限を使わない。無限範囲の論拠は第2節の上限である。

| $m$ | $b$ | $R_5(n)/(L_n/11^e)^4\bmod121$ | 既存の `Detects` の $(p,e)$ |
|---:|---:|---:|---:|
| 3,796,875 | 4 | 99 | (67,7) |
| 10,546,875 | 3 | 88 | (23,10) |
| 474,609,375 | 4 | 55 | (7,20) |

3例は第3四分区間内にあるが、いずれも既存の判定で検出される。
残る #871 の課題は、各残余根に対して奇付値をもつ素数の存在を示すこと。
上限だけでは低い導手間の相殺や候補素数の欠如を排除できない。

## 5. 既存の第2帯域判定を増大する範囲で通過する部分列（紙上）

[#1019](https://github.com/porarrirr/yamamura-conjecture/pull/1019) の対数を整数倍する方法を使う。
ここでは第4節の **付値がちょうど 1** の場合を保ち、各素数で異なる幅の箱を
平行移動して数える。全ての対数は底を明記しない限り自然対数とする。

$$
 m_t=3^{15+5t}5^{5t-9},\qquad
 n_t=m_t^2=C\,15^{10t},\qquad C=3^{30}/5^{18}=53.97312\ldots,\quad t\ge2 .
$$

実数 $P\ge29$ と整数 $H\ge2$ を取り、$2\le t\le H$ のうち、次の三条件を満たすものの個数を $N(H,P)$ とする。

- $n_t$ が第3四分区間の内部にある。
- $v_{11}(V_{n_t})=1$。従って $\operatorname{Gal}(F_{n_t}/\mathbf Q)\simeq S_{n_t}$。
- $5\le r\le P$ の全素数 $r$ に対して [`Detects`](../../Yamamura/Research/OddSquareCriterion.lean) が偽。

$R=C^2/6$ として、各素数 $29\le r\le P$ で
$$
 u_r=\max(1,\lfloor \log r/\log R\rfloor),\quad
 L_r=r^{1/u_r},\quad
 \alpha_r=\frac{\min\{\log(C/3),\log(2L_r/C)\}}{\log L_r}.
$$
$L_r\ge29>C/2$ なので $0<\alpha_r<1/2$（分子の二つの候補の和は $\log(2L_r/3)$）。
このとき

$$
 N(H,P)\ \ge\ (H+1)1024^{-5}\!
       \prod_{\substack{29\le r\le P\\ r\ \mathrm{prime}}}\alpha_r-2 .
$$

### 箱の体積による証明

小素数 $r=2,7,11,13,17$ に対し $u_r=1$、$\alpha_r=1/1024$ とする。
これらと $29\le r\le P$ の各素数を座標とし、トーラス上の点
$(10j u_r\log 15/\log r\bmod 1)_r$ を $0\le j\le H$ で取る。
各辺が長さ $\alpha_r$ の半開区間である箱を平行移動すると、その点数の平均は
$(H+1)\prod_r\alpha_r$。平均以上の箱内で最小の添字を引き、差 $0,1$ を捨てると、
右辺以上の相異なる $t\ge2$ が得られる。各座標である整数 $k_r$ に対して

$$
 |10t u_r\log 15/\log r-k_r|<\alpha_r,\qquad
 n_t=D_r L_r^{k_r},\qquad C L_r^{-\alpha_r}<D_r<C L_r^{\alpha_r}.
$$

- $r\ge29$ なら $3<D_r<2L_r$。任意の整数 $v$ について
  $n_t/r^v=D_r L_r^{k_r-u_rv}$ は指数が非負なら 3 より大きく、負なら 2 未満。
  第2帯域に入らない。
- 小素数の5座標では $53<D_r<55$。両端は $53^{1024}\cdot23<C^{1024}$ と
  $23C^{1024}<55^{1024}$ で確認できる。$r=2$ では $48<D_2<56$ なので第3四分区間の内部。
  $r=11$ では $11<D_{11}<121$ より先頭2桁は $\lfloor D_{11}\rfloor\in\{53,54\}\subset E$ であり、第4節より付値は 1。
  $r=7,13,17$ では区間 $(53,55)$ が $[2r^j,3r^j)$ とどの整数 $j$ についても交わらない。
- 省略した $r=5,19,23$ は第2帯域に入っても成功しない。
  全 $t\ge2$ で $n_t$ は法 $4,18,11$ でそれぞれ $1,9,3$。
  $2^4,2^{18},2^{11}$ は順に各法 $5,19,23$ で 1 なので、$3(2^{n_t}+1)$ は順に
  $4,0,4$ となり、いずれも平方。

### 範囲と限界

$\log L_r\to\log R$、従って
$\alpha_r\to\alpha=\log(C/3)/\log(C^2/6)=0.4672230278\ldots$。
分子の二つの対数が等しくなる $R$ を選ぶことで、この対称な誤差評価で許される幅が最大になる。
有限積の対数は $(\log\alpha+o(1))\pi(P)$。特に素数定理を使えば、
$0<\lambda<1/\log(1/\alpha)=1.314149\ldots$ を固定して

$$
 N(H,\lambda\log H\log\log H)\ \ge\
 H^{1-\lambda\log(1/\alpha)+o(1)} .
$$

従って任意の $\lambda<1/\log(1/\alpha)$、$\lambda>0$ について、無限に多くの $t$ で
$\lambda\log\log m_t\,\log\log\log m_t$ まで判定が成功しない。
実際、$\lambda$ より少し大きい許容定数を上の個数評価に使い、
$t\le H$ から $\log\log m_t\le \log H+O(1)$ を使えばよい。
この評価から、一つの $t$ が任意の $P$ に対して三条件を満たすとは結論できない。

具体例として $t=27$、$m_t=3^{150}5^{126}$ では $e=306$（底 11）、$u=44$、
正規化した $R_5$ は法 121 で 44。`Detects` が初めて成立するのは
$r=1087$、指数 105、$3(2^{n_t}+1)\equiv776\bmod1087$。
この例は三条件自体の検算であり、箱の構成から選んだ点とは限らない。
第4節のスクリプトはこの最小素数までを整数演算で全検査し、上記小素数の合同式と端点も確認する。
