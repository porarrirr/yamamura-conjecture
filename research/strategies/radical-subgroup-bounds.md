# 導手間の相殺に必要な大きさを有限体上の差と和から評価する

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)・
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の数学的研究。
基点 f03c6620。以下の数体への適用は紙上の証明案である。
[固定目標](../../Yamamura/Target.lean) の完全証明は残っている。

## 1　主張

奇数 $m\ge3$ と $n=m^2$ を固定する。$M$ を $n$ 以下最大の 2 冪とし
$3M/2\le n<7M/4$ と仮定する。$L=\operatorname{lcm}(1,\ldots,n)$、
$A=L(1+\sum_{k=1}^n X^k/k)$、$K_d=\mathbb Q(\zeta_d)$、
$R_d=N_{K_d/\mathbb Q} A(\zeta_d)$ とする。$R_1=A(1)$ も使う。
$A\bmod 2=X^M$ と複素共役により各 $R_d$ は正の奇数。
$W=\prod_{1<d\mid n} R_d$ と書く。

導手の任意の部分集合 $I$ に対し
$$
 V=\prod_{d\in I} R_d,\quad U=W/V,\quad
 E=\operatorname{lcm}_{d\in I}\{\min\{t\ge1:t/A(\zeta_d)\in\mathcal O_{K_d}\}\},
 \qquad H=V/E .
$$
すなわち $E$ は各 $\mathcal O_{K_d}/(A(\zeta_d))$ の直積の指数で、
$H$ は乗法行列の最大の Smith 不変因子を除いた積である。
$X_I=\prod_{p\mid V,\ p\nmid H,\ v_p(U)\text{ odd}}p$ とする。
$X_I\mid\gcd(V,U)$ なので、素因数分解を避けるには右辺で代用できる。

以下の選択で **$W$ が平方なら**
$$
 \boxed{\quad D^2\le H\operatorname{rad}(H) X_I .\quad}                 \tag{1}
$$
破れば $p\nmid H$ で $v_p(V)$ と $v_p(W)$ がともに奇数の素数が得られる。
[判別式の恒等式](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
$\operatorname{disc}(F_n)=nW/L^{n-1}$ と
[群への接続](../../Yamamura/Research/OddSquareGalois.lean) よりガロア群は $S_n$ である。

* 非自明な平方自由数 $r\mid m$ の任意の集合を選び、それぞれ
  $\mathcal D_r=\{d\mid n:\operatorname{rad}(d)=r\}$ 全体を $I$ に入れる。
  $D=\prod_r(2r-1)$ とできる。全ての $r$ を取れば $U=X_I=1$ なので $H\ge D$ が必要。
* $m=q^a$、$q\ge5$ が素数なら $c=(L/M-1)/2$ と
  $s=(-1)^{c(q-1)/2}(\frac{L/n}{q})$ を求める。$s=+1$ のとき $d=q$、
  $s=-1$ のとき **全ての** $d=q^j$ ($2\le j\le 2a$) を選べる。
  その任意の部分集合で $D=\prod_d(2d-1)$。特に $a=1$ で $s=-1$ なら
  全積について $H\ge2q^2-1$ が必要。
* $3\mid m$ で $n$ の 3 進先頭桁が 2 とする。$\ell\equiv2\pmod3$ は
  $m$ の任意の素因数。$u=3^i$, $v=\ell^j$, $i,j\ge1$, $d=uv\mid n$
  となる導手を、複数の $\ell$ をまたいで任意に選べる。
  このとき $D=\prod_{d\in I}(2(u-1)(v-1)-1)\ge\prod_{d\in I}d$。
  特に $m=3^a5^b$ なら $4ab$ 個の混合導手すべてで
  $D\ge(15n)^{2ab}$。この $I$ では純粋な 3 冪・5 冪の導手は補積 $U$ に入る。

* §6 の条件を満たす任意の混合導手では、単独で $D$ に少なくとも $d$ を掛けられる。
  $3^a5^b$ の上の評価は、5 進先頭桁が 2 以上でも使える。

これらの選択に、任意の他の導手を追加して $D$ を保ってもよい。
積の下限の証明で各導手を使うのは一度だけである。

**素数根で上層が非平方の場合。** §7 の (6) は上層の奇数剰余次数だけから得る評価。
§8 の (7) は $q\ge29$ で両層の奇付値を合わせた量 $Z$ に対し、内部の対を含め、
$q\bmod 8$ と $q^2\bmod5$ に応じて必要な下限を強める。
並行した [#1032](https://github.com/porarrirr/yamamura-conjecture/pull/1032) と
全ての $r$ の下限および二層の基本評価が重なる。さらに (9) は法 3 の指標を使い、(10) は個々の根で $q^5$ の次数の下限を検査する。
§6–8 に個別の混合導手、
上層だけの評価、二つの合同条件を使う改良をまとめた。

[従来の負符号 #689](https://github.com/porarrirr/yamamura-conjecture/blob/9d9db3af3603a3fa27f7a629ce87507d82922b43/research/strategies/cyclotomic-uniformizer-reciprocity.md)
と [Smith 不変因子 #805](https://github.com/porarrirr/yamamura-conjecture/blob/1bcf230427f27463f0dd3a8ba6f47e05c28eda00/research/strategies/odd-square-smith-reciprocity.md)
を出発点とする。[#1029](https://github.com/porarrirr/yamamura-conjecture/blob/4ce85bb59ee67e668067f65fecc0f30e5ab5a555/research/strategies/radical-majority.md)
の (5) は指定された種類の $r$ ごとに $2r+1$ を課した。
ここでは全ての $r$ ごとに $(2r-1)^2$ を課す。実際、全積で #1029 の
$J=(\prod_d N(A(\zeta_d)+Z))'(0)$ を使うと $J/W=\sum_d\mathrm{Tr}(1/A(\zeta_d))$、
よって $EJ/W$ は整数で $H\mid\gcd(W,J)$。同じ下限はこの最大公約数にも適用できる。

## 2　有理素数の下で重なる分の処理

各 $d\in I$ の $P\mid p$ を別々に数える。$t=v_P(A(\zeta_d))$、$e,f$ は
分岐指数と剰余次数。$t=0$ で $k_P=0$、$t>0$ では
$$
 k_P=\max\{k\ge0:k\equiv t\bmod 2,\ k\le\min(t,e)\}.
$$
非分岐なら $k_P=t\bmod2$。$B_d=\prod_{P}p^{f k_P}$、$B=\prod_{d\in I} B_d$
と置く。$0\le k_P\le t$ だから $V=B C^2$ となる正整数 $C$ がある。
各 $p\mid V$ に対し $k_p^0=\sum_{P:t>0,\ P\mid p}ef$、
$H_0=\prod_{p\mid V}p^{k_p^0-1}$ と置く。下の分岐の議論より $t>0$ なら $t\ge e$、
従って $k_p^0$ は直和環の $A$ 倍の法 $p$ の核次元である。各場所で
$\mathcal O_P/(p,A)$ の長さが $e$ となるためである。
Smith 標準形から $H_0\mid H$、$\operatorname{rad}(H_0)=\operatorname{rad}(H)$。よって
$$
 v_p(B)\le v_p(H_0)+1\le v_p(H)+1.                                     \tag{2}
$$
この式は同じ $p$ の寄与を全て合わせてから一度だけ 1 を加える。
$H$ を割らず $B$ を割る素数は $V$ で奇付値である。従って
$$
 B\mid H\operatorname{rad}(H)\prod_{p\mid V,\ p\nmid H,\ v_p(V)\text{ odd}}p.
$$
$W$ が平方なら最後の積は $X_I$ を割る。よって以下で $B\ge D^2$ を示せばよい。(1) の $H$ は $H_0$ に置き換えてもよい。

**分岐の場合。** $d=p^j h$, $j>0$, $p\nmid h$ とする。$p^a\le n<p^{a+1}$
なら $a\ge j$ で $A\bmod p$ は $X^{p^a}$ の多項式である。
$\zeta_d=\xi\eta$ を位数 $h,p^j$ の根に分けると
$A(\xi\eta)\equiv A(\xi)\bmod p\mathcal O_{K_d}$。
$\mathbb Q(\xi)$ は $p$ で非分岐だから、$t>0$ なら $t\ge e=\varphi(p^j)$。
従って $k_P\ge e-1$。
この消滅は同じ $h$ の全ての $p$ 冪の持ち上げに起こる。
$Q=p^f$, $f=\operatorname{ord}_h(p)$（$h=1$ では 1）とすると $Q\ge 2h+1$。
特に $\mathcal D_r$ のどこかでこの分岐消滅が起これば $p^2h\in\mathcal D_r$ で
$k_P\ge p(p-1)-1\ge5$。よって $Q^4\ge p^2(2h+1)^2>(2r-1)^2$ だけでも足りる。

## 3　有限体の同時条件

奇数位数 $d>1$ の乗法部分群 $S\subset\mathbb F_Q^\times$ と二次指標 $\chi$ を取り、
$\chi(0)=0$ とする。$Q$ は奇数。次の整数を置く。
$$
 T=\sum_{y\in S}\chi(1-y),\qquad C_+=\sum_{y\in S}\chi(1+y).
$$
任意の $\epsilon=\pm1$ について
$$
                         (T+\epsilon C_+)^2\le Q .                     \tag{3}
$$
実際、$\sum_x\chi(x-a)\chi(x-b)=Q[a=b]-1$。
$a\ne b$ では $x\mapsto 1+(a-b)/(x-a)$ が $x\ne a$ 上で 1 以外を一度ずつ取る。
$K_y(x)=\chi(x-y)+\epsilon\chi(x+y)$ とすると $S,-S$ が交わらないので
$\sum_x K_y(x)K_z(x)=2Q[y=z]-(1+\epsilon)^2$。
従って $\sum_x(\sum_{y\in S}K_y(x))^2\le2Qd$。
$S$ は奇数位数で全元が平方なので内側の和は $S$ 上で $T+\epsilon C_+$、
$-S$ 上ではその $\epsilon\chi(-1)$ 倍である。この $2d$ 項が (3) を与える。

特に全ての $y\ne1$ で $\chi(1-y)=-1$ なら
$\chi(1+y)=\chi(1-y^2)\chi(1-y)=1$。さらに $\chi(2)=1$ なら
$T=1-d$, $C_+=d$ で $Q\ge(2d-1)^2$ となる。
単に $S$ の差だけを数える場合に比べ、和の符号も使った点が重要である。

## 4　すべての位数の符号

ここからは $d$ の素因数上で $A(\zeta_d)$ が単元と仮定する。
$z=\zeta_d$、$0<a<d$、$w=z^a$ とする。奇素イデアルごとに剰余体の
二次指標を $\chi_P$ と書く。$b=\operatorname{ord}(w)$ として
$$
 \prod_{P:t>0}\chi_P(1-w)^t
 =(-1)^{c\varphi(d)/2+\mu(d)}
 \begin{cases}
  1 & b\text{ が二つ以上の異なる素因数を持つとき},\\
  (R_h/q) & b=q^s,\ d=q^j h,\ q\nmid h .
 \end{cases}                                                        \tag{4}
$$
ここで $(R_h/q)$ は Legendre 記号、$c=(L/M-1)/2$ である。
指数 $a$ を単元に限らないことが要点である。

実際、二次 Hilbert 記号の積公式を $A(z),1-w$ に適用する
（[Milne, Class Field Theory, Ch. VI](https://www.jmilne.org/math/CourseNotes/CFT.pdf)、
非分岐 2 進体での単元公式は [#689 §1](https://github.com/porarrirr/yamamura-conjecture/blob/9d9db3af3603a3fa27f7a629ce87507d82922b43/research/strategies/cyclotomic-uniformizer-reciprocity.md)）。
2 上では Frobenius $\sigma$ を使って
$\lambda(u)=(u^2/\sigma(u)-1)/2\bmod 2$ と置くと、記号の指数は
$\mathrm{Tr}(\lambda(A(z))\lambda(1-w))$。
$L/M$ は奇数で、法 4 に寄与する係数の添字は $M/2,M,3M/2$ だけだから
$\lambda(A(z))=c+z^M+z^{-M}$、$\lambda(1-w)=w/(1+w)$。
2 上の全ての場所のトレースをまとめると、標数 2 の原始 $d$ 乗根を一度ずつ数える。
逆数対では後者の値の和が 1 なので、合計は $c\varphi(d)/2+\mu(d)$。
$w\ne1$ は還元後も成立し、この計算に $b=d$ は不要である。

奇素点では $b$ が混合なら $1-w$ は単元。$b=q^s$ なら $q$ 上だけで
付値 $q^{j-s}$ を持ち、これは奇数。$A(z)$ はそこでは単元なので
$\chi_P(A(z))$ が残る。$q$ 上で $z$ の $q$ 成分は 1 になり、
$K_d/K_h$ は $q$ 上で完全分岐する。よってこれらの積は
$A(\zeta_h)$ の剰余体ノルムを全ての場所で掛けたものの指標、すなわち
$(R_h/q)$ である。他の奇素点で残るのが左辺で、複素素点の寄与は 1。
以上で (4) が従う。

$\mathcal D_r$ 全体で分岐消滅がなければ、各 $d$ の $w$ に同じ位数
$b\mid r$, $b>1$ を指定して (4) を掛けられる。$b=q$ のとき
$h$ ごとに $(R_h/q)$ は $2v_q(m)$ 回出る。$\sum_{d\in\mathcal D_r}\varphi(d)
=\prod_{q\mid r}(q^{2v_q(m)}-1)$ は 8 の倍数で、$\mu(d)$ は $d=r$ でのみ奇数。
従って積は **全ての** $b$ に対し $-1$ である。

また $\prod_{d\in\mathcal D_r}R_d\equiv1\pmod8$。
実際 $x=z^{M/4}$ と置くと $M\ge16$ で
$$
 (M/L)z^{-M}A(z)\equiv1+2x^{-2}+6x^2+4(x^{-3}+x^{-1}+x)\pmod8.
$$
逆数対の積は $1+4(x^3+x^{-3}+x^4+x^{-4})$。
従って $R_d\equiv1+4(c_d(3)+c_d(4))\bmod8$ で、$c_d$ は Ramanujan 和である。
各 $q\mid r$ の非自明な $q^{2v_q(m)}$ 乗根をすべて取ると、3 乗和も 4 乗和も
$-1$ である。従って $\mathcal D_r$ 上で足した二つの Ramanujan 和は等しい。

## 5　下限の証明

**全ての $r$。** 分岐消滅は §2 で処理した。他の場合には §4 より
$\mathcal D_r$ に少なくとも一つ奇付値の素イデアルがある。
二つ以上なら各剰余体に位数 $r$ の根があり、各ノルムが少なくとも $2r+1$。
同じ有理素数の上でも $B$ では別に数える。一つならその剰余体の大きさを $Q$ として
$Q\equiv1\bmod8$ が §4 と平方因子の除去から従い、$\chi(2)=1$。
その場所で $w$ を非自明な任意の $r$ 乗根に選べる。他の場所の指数は偶数なので
(4) を掛けた式が $\chi(1-w)=-1$ を与える。
従って §3 より $Q\ge(2r-1)^2$。いずれも $\prod_{d\in\mathcal D_r}B_d\ge(2r-1)^2$。

**素数冪。** $n=q^{2a}$、$q\ge5$ なら $A\bmod q=(L/n)X^n$ なので分岐消滅はない。
$d=q^j$ 上の (4) は $b$ によらず $j=1$ で $-s$、$j\ge2$ で $s$。
$3\nmid d$ より $c_d(3)=c_d(4)$ で、今回は個々の $R_d\equiv1\bmod8$。
負の導手ごとに上の議論を $r$ から $d$ に置き換えて $B_d\ge(2d-1)^2$ を得る。

**$d=3^i\ell^j=uv$。** $3^k\le n<3^{k+1}$ とすると先頭桁の仮定から
$A\bmod3=(L/3^k)X^{3^k}(1-X^{3^k})$。原始 $v$ 乗根で消えず、
$R_v\equiv\Phi_v(1)=\ell\equiv-1\bmod3$。
もし $\ell$ 上で消えれば §2 の $Q=\ell^f$ に対し $f=\operatorname{ord}_{u}(\ell)$ は偶数、
$Q\ge\ell^2$。$e=\varphi(\ell^j)$ は $e-3\ge j$ を満たすので
$Q^{e-1}\ge Q^2\ell^{2j}>(2d)^2$。これは必要な下限を超える。

残る場合は (4) が適用できる。$d=3\ell$ なら混合位数で負、
それ以外なら位数 3 で負なので常に奇付値の場所がある。
二つ以上なら $B_d\ge(2d+1)^2$。一つならその剰余体の $S=\mu_d$ に対し、
$y\ne1$ で $\chi(1-y)$ は位数だけで決まり、全ての混合位数で同符号。
$\chi(1+y)=1$ は $y^2$ が同じ位数であることから従う。
混合位数は $(u-1)(v-1)$ 個、残りの非自明元は $u+v-2$ 個。従って
$$
 |T|\ge d-2u-2v+3\ge2,\qquad C_+\ge d-2.
$$
(3) の符号を選ぶと
$B_d\ge Q\ge(2(u-1)(v-1)-1)^2\ge d^2$。最後の不等式は
$(u-2)(v-2)\ge3$ による。これで (1) を得た。

$m=3^a5^b$ で $a,b$ を独立に $1,\ldots,N$ から取ると、二つの先頭桁条件を満たす
指数対の割合は $\log_3(3/2)\log_2(7/6)$ に収束する。実際、3 進条件は
$\{2b\log_3 5\}\in[\log_3 2,1)$ であり、各 $b$ に対する 2 進条件は
$\{2a\log_2 3\}$ に長さ $\log_2(7/6)$ の区間を課す。どちらも無理回転で、
後者の区間の始点に関する一様性は有限等分した区間で内外から挟めばよい。
残余集合内の密度を主張するものではない。

## 6　混合導手を個別に選ぶ一般則

前節の 3 と $\ell$ は次の一般則の例でもある。二つ以上の素因数を持つ
$d\mid n$ に対し $s_d=\sum_{q^j\Vert d}(q^j-1)$ と置く。
次のいずれかなら単独で $I$ に入れ、$D$ に
$$
                      L_d=2d-3-2s_d\ge d                                \tag{5}
$$
を掛けられる。異なる導手で同時に使える。

1. $d$ は平方自由。
2. ある $q^j\Vert d$ について $(R_{d/q^j}/q)\ne+1$（零を含む）。
3. $R_d$ は非平方。

特に $h>1$、$q\nmid h$、$qh\mid n$ が $(R_h/q)\ne+1$ を満たせば、
**$q^j h$ の全ての許される高さ**に適用できる。入力は $q$ 進先頭桁
$b=\lfloor n/q^{\lfloor\log_q n\rfloor}\rfloor$ で計算できる。
$A\bmod q$ は単元倍の $H_b(X^{q^{\lfloor\log_q n\rfloor}})$、
$H_b(X)=\sum_{i=1}^{b}X^i/i$ であり、$\varphi(h)$ は偶数だから
$(R_h/q)$ は $\operatorname{Res}(\Phi_h,H_b)$ の法 $q$ での指標に等しい。

**証明。** 分岐消滅の標数 $p$ は 3 にならない。3 進先頭桁が 1,2 のどちらでも
$A\bmod3$ は 0,1 以外に根を持たないからである。$d=p^j h$、$p\ge5$ なら
§2 の $Q$ で $Q^{e-3}\ge p^{2j}$ が成り立つ。実際 $(p,j)=(5,1)$ 以外は
$e-3\ge2j$、例外でも $h>1$ は 4 を割らない奇数なので $f\ge2$。
よって $Q^{e-1}\ge(2h+1)^2p^{2j}>(2d)^2$。

分岐消滅がなければ、条件 1 は (4) の混合位数、条件 2 で $d$ が非平方自由なら
(4) の位数 $q$、条件 3 はノルムの付値から、奇付値の場所が存在する。
二つ以上なら直ちに足りる。一つなら §5 と同様、混合位数の $d-1-s_d$ 個は全て同符号、
従って $|T|\ge d-1-2s_d$、$C_+\ge d-2$ となる。これらを (3) に入れる。
$d-2s_d\ge3$ は二素因数で $(u-2)(v-2)\ge3$ に同値で、
新しい素数冪 $w$ を掛けると左辺が $(w-1)(d-2)$ 増加する。以上で (5) が従う。

**5 進側からも全ての $3^i5^j$ を得る。** 5 進先頭桁が 2,3,4 のいずれかなら、
$h=3^i$ として $(R_h/5)=-1$ となる。法 5 で
$$
 H_2=X(1+X/2),\qquad H_3=X(1+X)(1+2X),\qquad
 H_4=X(1-X)\Phi_6(X).
$$
$\Phi_{3^i}(z)=z^{2t}+z^t+1$、$t=3^{i-1}$ とすると、$z=-2,-1/2$ は位数 4 なので
値は $z^t$ で非平方。$\Phi_{3^i}(-1)=1$。最後の場合は $\Phi_{3^i}(1)=3$ が非平方で、
$\Phi_6$ との終結式は $i=1$ で 4、$i\ge2$ で 1 である（原始 6 乗根に代入）。
従って §1 の $m=3^a5^b$ の結論は **3 進先頭桁が 2 または 5 進先頭桁が 2 以上**
で適用できる。

## 7　素数根で上層の情報だけから得る制限

$m=q\ge7$ は素数、$n=q^2$、$R=R_q$, $S=R_n$ とする。ここでは
**$S$ が非平方で $W=RS$ が平方** と仮定する。上層の符号 $s$ はどちらでもよい。
例えば $n$ の 3 進先頭桁が 2 で $q\equiv2\bmod3$ なら $S\equiv\Phi_n(1)=q\bmod3$
なので非平方の仮定は自動である。$2,3,q$ は $W$ を割らない。$p=3$ では §6、
$p=q$ では §5 の単項式を使う。以下、場所の個数には **実際に奇付値の場所** だけを数える。

$p\mid S$ で $f_p=\operatorname{ord}_n(p)$ とする。上層のうち
剰余次数が奇数の場所の個数を $h_p$ とする（$f_p$ が偶数なら 0）。
下層の場所数も、上層で偶数剰余次数を持つ場所も入力に要らない。
$$
 \boxed{\quad G_S=\prod_{h_p>0} p^{2 f_p\lceil h_p/2\rceil-1}
                    \ \ge\ 8n(n-1)+1 .\quad}                       \tag{6}
$$
これは $H$（全導手）を割る。別に、両層の全ての奇付値の場所の剰余次数の和を
$a_p$ とし、$Z=\prod_p p^{a_p/2}$ を考える。$W$ の平方性から $a_p$ は偶数。
[並行した #1032 §6](https://github.com/porarrirr/yamamura-conjecture/blob/ed4b1175bcf94f46a4baf1f84d6b73f405712bff/research/strategies/radical-collision.md)
は $Z\ge(4n+1)(12n+1)$ を示している。§8 ではこれを合同類別に強める。
$G_S,Z$ は異なる量である。

**共通の準備。** $p\mid S$ なら $f_p=\operatorname{ord}_q(p)$
（[#305](https://github.com/porarrirr/yamamura-conjecture/blob/92d2487aa0143057103721261906a9cecda62b03/research/strategies/prime-square-teichmuller-parity-cut.md)）。
実際、異なれば前者は後者の $q$ 倍。$p\le n$ なら消滅を与える §6 の $H_b$ は
$b<q$ で次数不足。$p>n$ なら消える原始 $n$ 乗根を $z$、$y=z^q$ として、
相対最小多項式 $X^q-y$ による剰余の非定数項から
$\sum_{j=0}^{q-1} y^j/(a+qj)=0$ が $1\le a<q$ で成立する。
分母を払うと $\sum_j y^j=0$ で次数は $q-2$ 以下、$q-1$ 点で零だが $a=0$ では非零、矛盾。
従って $h_p$ が奇数なら下層にも次数 $f_p$ の場所がある。
$2 f_p\lceil h_p/2\rceil\le a_p$ であり、§2 より $G_S\mid H$、同様に $Z\mid H$。

$h_p>0$ なら $Q_p=p^{f_p}=1+2bn$、$3\nmid Q_p$ より $b\not\equiv1\bmod3$、
特に $b\ge2$。有理奇付値集合 $\mathcal P=\{p:v_p(S)\text{ odd}\}$ は
$h_p$ が奇数の素数の集合で、空でない。$G_S$ は $h_p>0$ ごとに $Q_p$ を含むので、
二つ以上の標数があれば (6) は明白。一つだけで $h_p\ge3$ でも足りる。

**$h_p=1$ で他は零の場合。** §5 より $S\equiv1\bmod8$、
ゆえに $p\equiv Q_p\equiv1\bmod8$。上層の偶数剰余次数 $g$ の場所では
$l^{g/2}\equiv-1\bmod n$（$l$ はその標数）である。奇素数冪の単元群の唯一の対合を使った。
その剰余体で $y\in\mu_n\setminus\{1\}$ に対し
$$
 (1-y)^{l^{g/2}-1}=-1/y,\qquad
 \chi(1-y)=(-1)^{(l^{g/2}+1)/2}.
$$
これは $y$ によらない。(4) 右辺も上層で全ての $y\ne1$ について同じ符号である。
従って残る奇数剰余次数の一場所で $\chi(1-y)$ は定数 $\epsilon=\pm1$。
その体で $\chi(2)=1$、全ての $y\in\mu_n$ で $\chi(1+y)=1$ なので
(3) から $Q_p\ge(2n-1)^2$。$f_p>1$ なら $G_S\ge pQ_p$ で足りる。
以下 $f_p=1$ とする。

$T=\mu_n\cup(-\mu_n)$ の前半に重み $a_x=1$、後半に $a_x=\epsilon$ を振ると、
異なる $x,y\in T$ で $\chi(x-y)=\epsilon a_xa_y$。実際、同じ側では
$\chi(-1)=1$ と差の定符号を使い、異なる側では和の正符号を使う。
$z\in T$ を一つ固定し、残りを $x\mapsto1/(x-z)$ で移す。
像の異なる二点間の差の指標は全て $\epsilon$ である。必要なら非平方を掛け、
素体の Paley グラフに大きさ $N=2n-1$ のクリークを得る。

[Hanson–Petridis の評価（Yip, Theorem 1.3）](https://arxiv.org/abs/2004.01175)
$N(N-1)\le(p-1)/2$ を使う。確認のため短い証明を記す。クリークを $Y$、
$k=(p-1)/2$ とし、一点からの差を数えると $N\le k+1$。
$c_a=1/\prod_{b\in Y\setminus\{a\}}(a-b)$ とおく。補間の最高次係数を比べると
$\sum c_a a^j=[j=N-1]$ ($0\le j\le N-1$)。よって
$$
 P(X)=\sum_{a\in Y}c_a(X-a)^{k+N-1}-(-1)^{N-1}
$$
は次数 $k$ である。実際 $k+N-1<p$ なので最高次の残る二項係数は非零。
各 $b\in Y$ で $0\le j\le N-2$ 階微分を評価すると $a\ne b$ なら
$(b-a)^k=1$ であり、$a=b$ の項は残りの正の冪で消える。
同じ補間式により定数項の補正も含めて全て零となる。重複度を数えて評価が従う。
ゆえに $p\ge8n^2-12n+5$、また $p\equiv1\bmod8n$ なので
$p\ge8n(n-1)+1$。以上で (6) が従う。

## 8　二層の合計を合同類別に強める

§7 の仮定で $q\ge29$ とする。次の下限では、下層・上層に内部の対が幾つあってもよい。
$$
 Z\ \ge\
 \begin{cases}
 (6n+1)(16n+1) & q^2\equiv1\bmod5,\\
 (10n+1)(18n+1)& q^2\equiv4\bmod5,\quad q\not\equiv1\bmod8,\\
 (4n+1)(12n+1)& q^2\equiv4\bmod5,\quad q\equiv1\bmod8 .
 \end{cases}                                                       \tag{7}
$$
最後の行は #1032 と同じ。鍵は二つの標数の間で符号が反転する状況と、
一つの標数の上層内部で反転する状況を同時に調べることである。

**準備。** $5\nmid S$。実際、§6 の $H_b/X$ は法 5 で次数 3 以下で、
$5^3-1<n$ なので原始 $n$ 乗根を持たない。従って $Q_p=1+2bn$ では
$n\equiv1\bmod5$ のとき $b=2$、$n\equiv4\bmod5$ のとき $b=3,8$ を除ける。

各標数で二層の場所の次数は等しい（両方に現れるときは §7）。
奇数次数なら全場所数が偶数で、二場所ずつに分ける。偶数次数なら一場所ずつに分ける。
各組の $Z$ への寄与は少なくとも $2q-1$。奇数次数なら $l^g\equiv1\bmod q$、
偶数次数なら $l^{g/2}\equiv-1\bmod q$ を使う。上層に現れる奇数次数の組なら
その寄与は $Q_l\ge4n+1$。従ってこのような組が二つあり、他にも組があれば
$(4n+1)^2(2q-1)$ だけで (7) の全ての右辺を超える。

**反転条件。** 下で使う [#868 §5](fixed-prime-pair-removal.md) の四乗剰余条件の特殊形を示す。
$Q=p^f=4q^2+1$、$f$ は奇数、$x$ は $\mathbb F_Q$ の原始 $q$ 乗根とする。
$F(i)=\chi(1-x^i)$ として
$$
                  F(ci)=-F(i)\quad(i\in(\mathbb Z/q)^\times)             \tag{8}
$$
となる $c$ があれば $q\equiv1\bmod8$。実際 $Q\equiv1\bmod4$ なので $F(-i)=F(i)$。
従って $\{\pm1\}$ で割った巡回群上で $c$ は偶数位数、よって $q\equiv1\bmod4$。
$q\equiv5\bmod8$ ならこの商群の位数は 2 の奇数倍で、(8) より $F$ の値の積は $-1$。
一方、各対から一つずつ代表元を選んで $z=\prod(1-x^i)$ とおくと、
$q=\prod_{i=1}^{q-1}(1-x^i)=z^2 x^{-\sum i}$。$x$ は奇数位数で $\chi(-1)=1$ だから
$\chi(z)$ は $q$ の平方根の指標に等しい。その一つは $\alpha=(1+2q)/2$ であり、
Jacobi 記号を使うと
$$
 \chi(\alpha)=(2/Q)((1+2q)/Q)=-(2/(1+2q))=1 .
$$
$Q\equiv2\bmod(1+2q)$ と $1+2q\equiv3\bmod8$ を使った。矛盾である。

**$|\mathcal P|\ge2$。** 各 $p\in\mathcal P$ から上下一場所ずつを選べる。
上で見た通り他に場所のない二組の場合で十分。$S\equiv1\bmod8$ から
$Q_p Q_l\equiv1\bmod8$、従って対応する $b$ は法 4 で等しく、異なる。
もし一方が $b=2$ ならその標数で (8) が必要である。
実際、各標数で下層の原始根の還元と上層の原始根の $q$ 乗の還元は
同じ体で $x,x^u$ と書ける。他方の標数でも同様にし、関数を $F,F'$ とすると
(4) から $F(i)F'(i)=-s$, $F(ui)F'(vi)=s$。よって $c=u/v$ で (8) が従う。
従って最初の二行では $b=2$ はない。$b\not\equiv1\bmod3$ も併せると、
法 4 の各類で小さい二つを比較して、最小の積を与える候補は
一行目で $(3,11)$、二行目で $(5,9)$、三行目で $(2,6)$ となる。
一行目の $(6n+1)(22n+1)$ は主張より強い。

**$\mathcal P=\{p\}$。** $Q_p\equiv1\bmod8$ より $4\mid b$。
$b=4$ は法 3 で除外され、$Q_p\ge16n+1$、さらに二行目では $Q_p\ge24n+1$。
上層で奇数次数の場所が一つだけなら §7 より $Q_p\ge(2n-1)^2$。
上下に一場所ずつだけなら、両層で同じ原始 $q$ 乗根に還元する $w$ を選ぶと (4) の符号が矛盾する。
ゆえに少なくとも別の一組があり、$Z\ge(2n-1)^2(2q-1)$。
$q\ge29$ ではこの値が三つの右辺を全て超える。

上層に別の奇数次数の場所があれば二組だけの場合を見ればよい。
二組とも $p$ 上なら $(16n+1)^2$ で足りる。異なる標数 $l$ にある組は、
$\mathcal P=\{p\}$ より二場所とも上層にある。
このとき $p$ の下層は一場所なので位数 $q$ の全ての元で符号 $-s$、
従って $p$ の上層も位数 $q$ では同じ定符号となる。
上層全体の符号は $s$ なので、$l$ の二場所での関数の積は定数 $-1$。
二場所の原始 $q$ 乗根の比を指数の比で表せば、$l$ で (8) が必要になる。
従って $Q_l$ の係数 $b$ は一行目で 3 以上、二行目で 5 以上、三行目で 2 以上。
それぞれの $Q_p Q_l$ の下限から (7) が従う。

### 法 3 の情報を残す改良

(7) は [#1032 の初期版](https://github.com/porarrirr/yamamura-conjecture/blob/ed4b1175bcf94f46a4baf1f84d6b73f405712bff/research/strategies/radical-collision.md)
との比較である。[その後の §6.5](https://github.com/porarrirr/yamamura-conjecture/blob/bae6e1b12c36ec32b48cdb7bf72f8aebb84fd310/research/strategies/radical-collision.md)
は第3四分位の素数冪根で一律に $(6n+1)(16n+1)$ を与えた。
ここで $q\ge31$、$S\equiv1\bmod3$ の素数根では次も得られる。
$$
 Z\ge
 \begin{cases}
 (6n+1)(30n+1)&n\equiv1\bmod5,\\
 (10n+1)(24n+1)&n\equiv4\bmod5,\quad q\not\equiv1\bmod8 .
 \end{cases}                                                        \tag{9}
$$
$S\bmod3$ は $n$ の 3 進先頭桁が 1 なら 1、2 なら $q\bmod3$。
上で二組以外に場所がある場合と、上層の奇数次数が一場所の場合の評価は
$q\ge31$ ではどちらも $(10n+1)(24n+1)$ を上回る。
残る場合、$\prod_{p\in\mathcal P}Q_p\equiv S\bmod3$ を使う。

* $\mathcal P$ が二元なら二つの $b$ は法 3 でも等しいので、法 12 で等しい。
  一行目では最小でも $3,15$。二行目では $b=2,3$ を除けるので $5,17$ 以上。
* 一元なら共有する $b$ は 12 の倍数。一行目では 12 自体が法 5 で消えるので
  $24$ 以上、別の組の係数は 3 以上。二行目ではそれぞれ 12 以上と 5 以上。

以上は上層で二つの場所を対にした場合も含む。

### 上層の小素数での指標から、個々の根でさらに大きい下限を得る

ここでは $q\ge7$ とし、まず **$W$ の平方性も $S$ の非平方性も仮定しない**。
$T=(2q-1)(2n-1)^2$、$U_0=\lfloor(T-1)/(4n+1)\rfloor$ とする。
$S$ を割らない奇素数の任意の有限集合 $\Lambda$ に対し、$z$ の法 $\ell\in\Lambda$
の指標を、正を 0、負を 1 として並べたベクトルを $v(z)$ とする。
いずれかの $\ell$ で零ならベクトルを定義しない。候補の集合を
$$
 \mathcal C=\{z=1+2bn: b\ge2,\ z\le U_0,\ v(z)\text{ が定義される}\}
$$
とする。次の有限検査を考える。

1. $v(S)\ne0$ で、どの $z\in\mathcal C$ も $v(z)\ne v(S)$。
2. 異なる $z,z'\in\mathcal C$ で $zz'<T$ なら $v(z)+v(z')\ne v(S)$（法 2）。

**結論。** 検査成功なら $S$ は非平方である。さらに $\mathcal P$ が一元なら
その $Q_p>U_0$、二元以上なら $\prod_{p\in\mathcal P}Q_p\ge T$。
いずれも $W$ の仮定は不要である。加えて
$$
                       W\text{ が平方なら } Z\ge T .                    \tag{10}
$$

実際、$p\in\mathcal P$ では $f_p\mid v_p(S)$ かつ $f_p$ は奇数だから、
$S/\prod_{p\in\mathcal P}Q_p$ は整数平方。従って一元の場合と二元の場合は検査 1,2 で従う。
二元で積が $T$ 未満なら両者とも $U_0$ 以下であり、異なる標数の素数冪は異なる。
三元以上なら $(4n+1)^3>T$。これで最初の結論を得る。
$W$ が平方なら $Z$ はこの積を含む。一元の場合、上層に他の奇数次数の場所があれば
さらに $4n+1$ 以上を掛けられる。なければ (7) の証明で既に $Z\ge T$ を得ている。
これで (10) が従う。

**検査の実装。** $\ell\ne q$ で §6 の $H_b$（ここでの $b$ は $\ell$ 進先頭桁）を使う。
$A$ の単元定数倍は $\varphi(n)$ が偶数なので指標に影響せず、$\ell$ 冪乗は
原始 $n$ 乗根を置換する。$\Phi_n=(X^n-1)/(X^q-1)$ なので
$$
 (S/\ell)=\left(\frac{\operatorname{Res}(X^n-1,H_b)
                             \operatorname{Res}(X^q-1,H_b)}{\ell}\right)
$$
を右辺非零の場合のみ使う。終結式は $H_b$ による剰余から、最高次係数の冪を戻して計算する。
$z$ を昇順に見て、$z^2<T$ のときのみ各ベクトルに対する最小の $z$ を記録する。
現在の $z'$ に対して $v(S)+v(z')$ の記録だけを確認すれば十分。
$|\Lambda|$ を固定したとき候補数は $O(q)$、記録数は $O(\sqrt q)$ で済む。

[再現コード](../../Yamamura/Research/check_upper_characters.py) では $q=1284263$ で
使える小さい方から 34 素数（最大 151）を使い、$v(S)$ のビット列を下位から詰めた整数は
1478592802。$2\le b\le1284262$ で候補 290058 個、記録 364 個、両検査に成功した。
従って上層だけで $\prod_{p\in\mathcal P}Q_p>4236349070747695068$、
全積が平方なら $Z\ge27948575075953991137465684915725$。
この例は第3四分位かつ既存の有限検証境界以上という条件で選んだ。
全ての第2帯域の検査を通るとの主張はない。下層の指標を使わず、上層の奇付値の大きさを制限した。

## 9　検算と検証の境界

Python 3.12.16、python-flint 0.9.0 で次を確認した。
各 $E$ は $A$ の $\Phi_d$ を法とする逆元を有理数上で計算し、分母の最小公倍数を取った。
整数の冪基底を使っているのでこれが最小の正分母である。

| $m$ | $I$ | $V$ のビット長 | $H$ | $D$ |
|---:|---|---:|---:|---:|
| 5 | 全て | 830 | 31 | 9 |
| 7 | 全て | 3425 | 1 | 13 |
| 21 | 全て | 279393 | 1 | 2665 |
| 225 | 15, 45 | 2336653 | 1 | $15\cdot63$ |

全行で $V$ は非平方。$m=5$ では $H<D$ は成立せず、これは十分条件の限界を示す。
$m=3^a5^b$ で $(a,b)=(2,2),(5,6),(9,5),(10,17),(20,30)$ のとき、
§6 の混合導手数は順に 16,120,180,680,2400、$D$ のビット長は 168,2964,5174,39592,250280。
この計算は (5) の積だけで、大きい例での $H$ の評価を含まない。

**$m=225$ の補足。** $p\le n=50625$ を全て調べ、$\Phi_d$ と §6 の $H_b/X$ の
法 $p$ の共通根は、導手 15 で $p=61$ に一つ、導手 45 では皆無だった。
$p=61$ で $b=13$、$\gcd(H_{13}/X,X^n-1)=X-12$ である。
$z=12^{61}\bmod61^2=2696$ は位数 15 の持ち上げで、$z^{61}=z$ より
$$
 61^2 F_n(z)\equiv \sum_{j=1}^{829}(61/j)z^j
 \equiv2501=41\cdot61\pmod{61^2}.
$$
左の和では添字が 61 の倍数の項だけが残る。よって $v_{61}(W)=1$。
これは [#368](https://github.com/porarrirr/yamamura-conjecture/pull/368) の先頭桁 13 の場合とも一致する。

さらに $H=1$ よりこの部分積の各素因数では消滅する場所が一つで非分岐、剰余次数 1 である。
$R_{15},R_{45}$ はともに法 8 で 5。$R_{45}$ には $n$ を超える奇付値素数があり、
$R_{15}$ でも 61 だけなら $B_{15}=61<15^2$ で (5) に反するので、
$n$ を超える奇付値素数がある。両者は異なる。他の導手でのこの二素数の付値は未判定である。


[Lean](../../Yamamura/Research/RadicalSubgroup.lean) は有限体の相関式、(3)、
全差が負の場合の下限、(2) と $V=BC^2$ を入力とした整除と部分積の判定、
およびその条件から固定多項式の対称群への接続を扱う。
数体での入力の構成と (4)、各 $I$ での $D^2\le B$、(5)–(10) は紙上である。
[再現コード](../../Yamamura/Research/check_radical_subgroup.py) は小さい実例の計算用。

~~~sh
lake exe cache get
lake build Yamamura.Research.RadicalSubgroup
python3 Yamamura/Research/check_radical_subgroup.py
python3 Yamamura/Research/check_upper_characters.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/subgroup.json
~~~

未解決なのは、任意の残余根で (1) の右辺を十分小さく抑えるか、
(1) が成立していても消えない奇付値を強制することである。
