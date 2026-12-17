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

これらの選択に、任意の他の導手を追加して $D$ を保ってもよい。
積の下限の証明で各導手を使うのは一度だけである。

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
 k_P=\max\{k\ge0:k\equiv t\bmod 2,\ k\le t-\lceil t/e\rceil+1\}.
$$
非分岐なら $k_P=t\bmod2$。$B_d=\prod_{P}p^{f k_P}$、$B=\prod_{d\in I} B_d$
と置く。$0\le k_P\le t$ だから $V=B C^2$ となる正整数 $C$ がある。
また $v_p(E)=\max_{P\mid p}\lceil t/e\rceil$。最大を取る一場所で
$f(t-k_P)\ge\lceil t/e\rceil-1$ なので
$$
 v_p(B)\le v_p(H)+1.                                                   \tag{2}
$$
この式は同じ $p$ の寄与を全て合わせてから一度だけ 1 を加える。
$H$ を割らず $B$ を割る素数は $V$ で奇付値である。従って
$$
 B\mid H\operatorname{rad}(H)\prod_{p\mid V,\ p\nmid H,\ v_p(V)\text{ odd}}p.
$$
$W$ が平方なら最後の積は $X_I$ を割る。よって以下で $B\ge D^2$ を示せばよい。

**分岐の場合。** $d=p^j h$, $j>0$, $p\nmid h$ とする。$p^a\le n<p^{a+1}$
なら $a\ge j$ で $A\bmod p$ は $X^{p^a}$ の多項式である。
$\zeta_d=\xi\eta$ を位数 $h,p^j$ の根に分けると
$A(\xi\eta)\equiv A(\xi)\bmod p\mathcal O_{K_d}$。
$\mathbb Q(\xi)$ は $p$ で非分岐だから、$t>0$ なら $t\ge e=\varphi(p^j)$。
従って $k_P\ge e-1$。実際 $t-\lceil t/e\rceil+1$ は単調で $t=e$ では $e$。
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

## 6　検証の境界

[Lean](../../Yamamura/Research/RadicalSubgroup.lean) は有限体の相関式、(3)、
全差が負の場合の下限、(2) と $V=BC^2$ を入力とした整除と部分積の判定、
およびその条件から固定多項式の対称群への接続を扱う。
数体での入力の構成と (4)、各 $I$ での $D^2\le B$ は紙上である。
[再現コード](../../Yamamura/Research/check_radical_subgroup.py) は小さい実例の計算用。

~~~sh
lake exe cache get
lake build Yamamura.Research.RadicalSubgroup
python3 Yamamura/Research/check_radical_subgroup.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/subgroup.json
~~~

未解決なのは、任意の残余根で (1) の右辺を十分小さく抑えるか、
(1) が成立していても消えない奇付値を強制することである。
