# 相対位数を重みに入れた奇付値素数の評価

[#871 の作業記録](https://github.com/porarrirr/yamamura-conjecture/issues/871#issuecomment-7800415413) ・
[Lean](../../Yamamura/Research/HarmonicFibreDegree.lean)

奇数 $m\ge3$、$n=m^2$、$A_n=\operatorname{lcm}(1,\ldots,n)(1+\sum_{j=1}^n X^j/j)$ とする。
すべての導手 $1<d\mid n$ で次数は固定し、
$$
 R_d=\operatorname{Res}(\Phi_d,A_n),\qquad
 S_d=\sum_{\substack{p\le n\\ v_p(R_d)\ {\rm odd}}}\log p,\qquad
 L=\log m,\quad \ell=\log L
$$
と書く。$m$ が十分大きいとき、次の二つの上界を提案する。零点仮説は使わない。

1. $1\le B\le L$ に対し
   $$\sum_{n/d\le B} S_d \ll Bm\,\ell^4/L. \tag{1}$$
2. 下位を含めたすべての導手で
   $$\sum_{1<d\mid n}\frac d n S_d \ll m\,\ell^5/\sqrt L. \tag{2}$$

(1) は同じ素数が複数の導手に現れるたびに数える。
[#982 §1–4](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md)
の和集合の評価で $B^{3/2}$ を生じた、欠ける素因数の選び方を含めて処理する。
鍵は、固定した導手で相対位数 $w$ に応じて素数を数える区間をさらに $1/w$ 倍すること。
これで持ち上げの深さの個数が約数個数ではなく約数の逆数和として現れ、導手を動かす余地が生じる。
(2) は $d$ の小さい項の重みが小さいので、全積の奇付値の和の上界には使えない。

## 1. 調和多項式の共通因子

$p\nmid n$ とする。$F=\operatorname{ord}_d(p)$、$R=\operatorname{rad}(d)$、
$g=\operatorname{ord}_R(p)$、$w=F/g$ と置く。
$v_p(R_d)$ が奇数なら $F$ は奇数である。実際、整数終結式は円分体でのノルムであり、
$p$ 上の素イデアルの剰余次数はすべて $F$ である
（[#991](https://github.com/porarrirr/yamamura-conjecture/pull/991)）。
また原始 $d$ 乗根 $x$ の一つで $A_n$ の法 $p$ への還元が消える。
$p^e\le n<p^{e+1}$、$b=\lfloor n/p^e\rfloor$ とする。
分母が $p^e$ の倍数の項だけが残るため、還元は非零定数と
$H_b(X)^{p^e}$ の積であり、$H_b(X)=\sum_{j=1}^b X^j/j$ は $x$ で消える。

$D=\gcd(d,p^g-1)$ とすると $R\mid D$ であり、
任意の $k>0$ について $d\mid p^{gk}-1$ と $d/D\mid k$ は同値。
これは $d$ の各素因数が奇数であることと付値の持ち上げから従う。
ゆえに $d/D=w$、$x^w$ は位数 $D$ を持ち、その最小多項式 $M$ の次数は $g$。
$M(X^w)$ は $x$ で消えるモニックな次数 $F$ の多項式だから $x$ の最小多項式であり、
$M(X^w)\mid H_b(X)$。特に $w\le b<p$ である。

ここで [#626 の二群への分割](https://github.com/porarrirr/yamamura-conjecture/blob/f27dbdace757a71c044ab11f828677a227897f6d/research/strategies/clipped-harmonic-fibre.md)
を用いる。$b=wq+r,\ 0\le r<w$ とし、行番号 $i=1,\ldots,w$ をとる。
$X^{w-i}H_b(X)$ の $w$ の倍数次数の項を取り出して指数を $w$ で割ると、
$$
 X\sum_{j=0}^{u-1} X^j/(wj+i),\qquad u=q+\mathbf1_{i\le r}
$$
を得る。$M(X^w)$ の因子は $M(X)$ として外に出る。$M$ は $X$ と互いに素なので各行を割る。

同じ長さ $u$ の行の集合 $I$ に対して
$C_I=\sum_{j<u} X^j/\prod_{i\in I}(wj+i)$ と置く。
$C_{I\setminus\{i\}}=wX C_I'+iC_I$。帰納法でサイズ $a\ge2$ の集合から
異なる二行をそれぞれ除いた式の差を取ると $M^{a-1}\mid C_I$、
元の式から $M^{a-1}\mid C_I'$。
$C_I=M^{a-1}Q$ として微分すると $M\mid (a-1)M'Q$。
分離性と $a-1<p$ により $M\mid Q$。一行の場合から始めれば $M^a\mid C_I$ である。
$C_I$ の定数項は非零であり、二群で $(w-r)g\le q-1,\ rg\le q$。
したがって $pb\le n$ より
$$
                   pFw=pw^2 g\le 2n.                                  \tag{3}
$$
Lean の `harmonic_degree` は調和係数、$1\le w\le b$、$pb\le n$、
$1,\ldots,b$ の可逆性、$M$ の非零性・分離性・$X$ との互いに素性、
$M(X^w)$ による整除から (3) を証明する。
終結式からこの入力を作る段階、以下の数え上げと解析的帰結は紙上の候補である。

## 2. 素数を数える区間と重み

$d$ の各素因数を $r$ と書く。$W=d/R$ とし、
$y$ は法 $R$ の奇位数部分群の一様な元、$g$ はその位数、
$\gamma=(g,W),\ t=g/\gamma$ とする。
$e_R=\sum_{r\mid R}(v_2(r-1)-1)$、$k_R=\omega(R)$ と置く。示す評価は
$$
 \frac d n S_d
 \ll R\,2^{-k_R-e_R}
      \mathbb E_y\left[\frac1t
        \sum_{j\mid W/\gamma}\frac{\varphi(j)}{j^2}\right]
      +O(m^{1-\delta})                                                  \tag{4}
$$
で、$\delta>0$ は絶対定数。内側の和は $\prod_{r\mid m}(1-1/r)^{-1}\ll\ell$。
最後の評価は $r\le L$ で Mertens の積を使い、$r>L$ では
$\omega(m)=O(L)$ を使えばよい。

**篩の一様性。** [#998 §2a](https://github.com/porarrirr/yamamura-conjecture/blob/6cd241a80c37e0ab42f026aa48ebc5eeff568b1b/research/strategies/lifted-order-sieve.md)
の議論を $d$ に適用する。$p\mid n$ の寄与は導手ごとに高々 $2L$ なので除く。
法 $d$ の単元を $r^b\parallel d$ ごとに
$f_r=\operatorname{ord}_r(p)$ と
$j_r=\max\{1\le i\le b:p^{f_r}\equiv1\bmod r^i\}$ で分類する。
局所位数は $f_r r^{b-j_r}$。よって各類 $\mathcal C$ で $F,g,w$ は固定される。
奇位数の類に限り、$T=\min(n,\lfloor2n/(Fw)\rfloor)$、$\rho=|\mathcal C|/d$ とする。
$(a,d)=1$ のとき
$$
 \#\{k:1\le k\le T/a,\ ak\bmod d\in\mathcal C\}
             =\rho T/a+O(m^{1-\beta})                                  \tag{5}
$$
となる絶対定数 $\beta>0$ がある。

実際、法 $r^{j_r}$ で位数がちょうど $f_r$ であることを課し、
$j_r<b$ なら法 $r^{j_r+1}$ でも同じ位数となる場合を引く。
各位数に Möbius 反転を使うと、各項はある $Q\mid d$ に対する部分群 $U$ の検査となる。
局所群が巡回群で、指定する位数は $r-1$ の約数だから $|U|\le R\le m$。
全導手、全類、反転項を通じた項数は
$\tau(n)^2 2^{\omega(m)}\prod_{r\mid m}\tau(r-1)^2=m^{o(1)}$ 以下。
ここでは任意の $\eta>0$ で $\tau(x)\le C_\eta x^\eta$ と $\omega(m)=o(L)$ を用いた。

区間の完全周期は正確に数える。端数で $|U|\le m^{1/2}$ なら自明な評価でよい。
それ以外では非零加法指標の導手を $D\mid Q$ とする。
$Q/D\le m^{1/4}$ なら法 $D$ への像は $m^{1/4}$ を超え、従って $D^{1/8}$ を超える。
[Bourgain, 2007, p.351, Remarks (2)](https://doi.org/10.1016/j.crma.2007.01.019)
の任意法の部分群に対する原始周波数の評価を像に使い、核の大きさを掛ける。
完全和は $|U|D^{-c}\le m^{1-c/4}$ 以下である（$c>0$ は絶対定数）。
区間の正規化 Fourier 係数の絶対値和は $O(\log(2Q))$。
$Q/D>m^{1/4}$ なら導手 $D$ の係数だけの絶対値和は、等比和から
$O((D/Q)\log(2D))$ なので完全和を $m$ で抑える。
単元倍は各導手の指標を置換し、$\tau(Q)=m^{o(1)}$。これで (5) が従う。

簡単のため $0<\beta<1/2$ とし、$z=\lfloor m^{\beta/8}\rfloor$ と置く。
$G=\sum_{j\le z,(j,d)=1}\mu^2(j)/\varphi(j)$ とし、
$a\le z,(a,d)=1$ で
$\lambda_a/a=G^{-1}\sum_{a\mid j,\ j\le z,(j,d)=1}\mu(j/a)\mu(j)/\varphi(j)$、
範囲外で零とする。$\lambda_1=1,\ |\lambda_a|\le a$。
$\gcd(a,b)=\sum_{j\mid a,b}\varphi(j)$ と反転から
$\sum_{a,b}\lambda_a\lambda_b/[a,b]=1/G$（角括弧は最小公倍数）。
整数の逆数和を根基でまとめ、$d$ 上にのみ素因数を持つ部分を分けると
$G\ge\sum_{j\le z,(j,d)=1}1/j\ge(\varphi(d)/d)\log z$。
$z$ より大きい素数では $(\sum_{a\mid p}\lambda_a)^2=1$ なので、全整数に拡張し
(5) を使うと素数の個数は $\rho T/G+O(z^4m^{1-\beta}+z)$ 以下。
$\log p\le 2L$ を掛けて合計し、$d/n$ を掛ければ、主項は定数倍を除き
$$
       \frac{d}{\varphi(d)}
       \sum_{\substack{x\in(\mathbb Z/d)^\times\\F(x)\ {\rm odd}}}
                 \frac{1}{F(x)w(x)} .                                   \tag{6}
$$
誤差はある $\delta>0$ について $O(m^{1-\delta})$ になる。

**相対位数の和。** 法 $d$ の単元群は法 $R$ の単元群と位数 $W$ の巡回群の直積。
$y$ を固定し、後者の元を $z'$ とすると $w=\operatorname{ord}((z')^g)$。
$g$ 乗写像は像の各点に $\gamma$ 個の逆像を持つから
$\sum_{z'}1/(Fw)=\gamma g^{-1}\sum_{j\mid W/\gamma}\varphi(j)/j^2$。
奇位数の $y$ は $\varphi(R)2^{-k_R-e_R}$ 個で、$d/\varphi(d)=R/\varphi(R)$。
これが (4) である。

## 3. 上位導手の和

$m=\prod r^{a_r}$、$J=m/\operatorname{rad}(m)$ と書く。
(4) の $R2^{-k_R}$ を $m$ で割った量は各素数で、$r$ が $d$ に現れるなら
$1/(2r^{a_r-1})$、現れないなら $1/r^{a_r}$ である。
導手を全部動かしたときの総和は
$$
 \prod_{r\mid m}\frac{a_r+1/r}{r^{a_r-1}}\ll \ell J^{-1/3}.              \tag{7}
$$
実際 $a\le2^{a-1}\le r^{2(a-1)/3}$ である。
以下、(4) の誤差は $\tau(n)=m^{o(1)}$ により吸収できる。

$n/d\le B\le L$ なら (4) を加える際の倍率 $n/d$ を $B$ とできる。
$J>L^{12}$ なら (7) で十分。$\omega(m)>6\log_2 L$ なら、
各導手で $R2^{-k_R}/m\le 2^{-\omega(m)}$ かつ対象は高々 $L$ 個なので十分。
以下では両者の逆を仮定する。

$m$ を割る $L$ より大きな素数を $r_1<\cdots<r_v$ と並べる。
これらはすべて $d$ で指数 $2a_r$ のまま残る。
$2^v\ge L/(100\ell^2)$ なら (7) でこれらの素数の局所和を単一の項に替え、
$2^{-v}$ が得られる。従って (4) の内側の和の $O(\ell)$ を含めて (1) が従う。

残る場合には、ある $i$ で
$$
                r_i>L^{40}\prod_{r\mid m,\ r< r_i}r.                     \tag{8}
$$
実際、小さい素数の積の対数は $6\ell^2/\log 2$ 以下。
(8) がすべて失敗すれば、大きな素数を一つ追加するごとに積の対数は
高々二倍に $40\ell$ を足したものとなり、
$\log\operatorname{rad}(m)\le 2^v(6\ell^2/\log 2+40\ell)<L-12\ell$
となって矛盾する。

各 $d$ で $e_R>4\log_2 L$ なら直接 (7) を使える。
さもなくば $t>L^2$ の寄与は $1/t$ から抑えられる。
固定した $t\le L^2$ について $y$ の $r_i$ 成分の位数は $Wt$ を割る必要がある。
$W\mid \operatorname{rad}(m)J^2$ だから
$$
 (r_i-1,Wt)\le L^{26}\prod_{r\mid m,\ r<r_i}r < r_i L^{-14}.
$$
奇位数群のサイズは $(r_i-1)/2^{v_2(r_i-1)}\ge(r_i-1)/(2L^4)$。
従ってこの条件の確率は $O(L^{-10})$、$t$ で合計しても $O(L^{-8})$。
(7) で和を取れば (1) が従う。

## 4. 下位を含む重み付きの和

ここでは $n/d$ の制限を外す。$J>L^{12}$ は (7) で済み、
$R<\sqrt m$ の導手は (4) と約数上界だけで済む。
残る各根基 $R$ を固定する。$r\mid R$ ごとに独立に $b_r$ を
$1,\ldots,2a_r$ から一様に選び $d=\prod_{r\mid R}r^{b_r}$ とする。
$y$ の分布はこの選択と独立である。$W_*= \prod_{r\mid R} r^{2a_r-1}$、
$\gamma_*=(g,W_*)$、$t_*=g/\gamma_*$ とする。

$y$ を固定し、(4) の内側の約数和を $O(\ell)$ で抑えた後、
$1/t$ を **導手にわたって平均** する。$a_r=1,\ r\mid\gamma_*$ の場合、
$b_r=1$ なら $1/t$ に $1/t_*$ と比べてさらに $1/r$ が掛かる。
それ以外の成分では増加しない。従って
$$
 Z(y):=2^{-e_R}\prod_{r\mid R}\frac{a_r}{r^{a_r-1}}\,
             \mathbb E_b(1/t)
 \ll \min\left(2^{-e_R},\frac1{t_*},
          \frac{\ell\,2^{-e_R}}{\tau(g)}\right).                       \tag{9}
$$
最後の項を確かめる。指数一の各 $r\mid\gamma_*$ では平均が $(1+1/r)/2$。
$a_r\ge2$ の各素数では $\tau(r^{v_r(\gamma_*)})\le2a_r$ で、
$2a_r^2/r^{a_r-1}\le1$ は $r\ge 11$ なら常に成り立つ。
$3,5,7$ では各々有界なので絶対定数に吸収できる。
$\prod_{r\mid m}(1+1/r)\ll\ell$ と
$\tau(g)\le\tau(\gamma_*)t_*$ から (9) となる。

一様に $\mathbb E_y Z\ll\ell^3/\sqrt L$ を示す。
(9) より、調べる必要があるのは
$$
           2^{e_R}\le L,\qquad t_*\le L,\qquad
           2^{e_R}\tau(g)<\sqrt L/(100\ell^2)                               \tag{10}
$$
を同時に満たす $y$ に限る。この範囲の $g$ は $\exp(O(\ell^2))$ 通り以下。
実際 $\gamma_*$ の素因数は $O(L)$ 個の候補から高々 $\log_2 L$ 個を選び、
各指数は $O(L)$ 通り、さらに $t_*$ を選べばよい。
具体的には十分大きな $m$ で $L(1+4L^2)^{1+\log_2 L}\le\exp(5\ell^2)$ 通り以下。

* $k_R\ge\sqrt L$ の場合、固定した $g$ で $r-1$ の奇数部分が $g$ を割る
  $r\mid R$ は高々 $(e_R+1)\tau(g)\le2^{e_R}\tau(g)<k_R/2$ 個。
  奇数部分と $v_2(r-1)$ の二つで $r$ が決まるためである。
  残りの各成分で位数が $g$ を割る確率は高々 $1/3$。
  独立性と $g$ に関する和で (10) の確率は $O(L^{-2})$。
* $k_R<\sqrt L$ の場合、最大素因数 $r_{\max}$ は
  $\log r_{\max}\ge\sqrt L/2$。$g<\exp(\sqrt L/4)$ はこの一成分で
  確率 $O(L\exp(-\sqrt L/4))$ 以下（固定した $g$ ごと）。
  それ以上なら $s=\omega(\gamma_*)$ として
  $2^s\le\tau(g)<\sqrt L/(100\ell^2)$。
  $\log\operatorname{rad}(\gamma_*)\ge\sqrt L/4-25\ell$ は
  $\gamma_*/\operatorname{rad}(\gamma_*)\mid J^2$ から従う。
  よってある $r\mid\gamma_*$ について
  $$ r>\exp(10\ell^2)\prod_{u\mid\gamma_*,\ u<r,\ u\ {\rm prime}}u $$
  である。さもなくば §3 の倍増の議論で対数が $10\ell^2 2^s<\sqrt L/10$ となる。
  この $r$ は $(r-1,g)\le rL^{25}\exp(-10\ell^2)$ を満たすので、
  対応する成分の確率は固定した $g$ ごとに $O(L^{26}\exp(-10\ell^2))$。
  すべての $g$ にわたり和を取っても $O(L^{-2})$ である。

これで期待値の評価が得られた。

(4) を $m$ で割り、この根基で合計すると、
主項は $\ll\ell\,\mathbb E_y Z\prod_{r\mid m,\ r\nmid R}r^{-a_r}$。
現れない素数の選択で和を取ると $\prod_{r\mid m}(1+r^{-a_r})\ll\ell$。
これで (2) が従う。

## 5. 平方類の関係が残る範囲

ここだけ RH と原始二次 Dirichlet 指標の GRH を仮定する。
任意の非平方部分積 $V$ に対し、$c=\prod_{v_p(V)\ {\rm odd}}p$ とすると
$\log c\gg m$ である
（[#982 §5](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md)）。
実際、$3n/4<p<9n/10$ の各素数では $A_n$ の還元が単項式で、
すべての $R_d$ は平方単元になる。これは $\Phi_d$ の次数が偶数で定数項が 1 だからである。
$R_d>0$ は非消滅と共役対から従う。
従って $c>1$ に付随する導手 $4c$ 以下の非主二次指標はこの区間の全素数で 1 となる。
区間の内部に台を持つ固定した非負で非零の滑らかな重みを用いた明示公式で
主指標と比較すると $n\ll\sqrt n\log(4c)+\sqrt n\log^2 n$。
最後の項は高次の素数冪を除く費用である。

よって **$B=o(L/\ell^4)$** なら、$n/d\le B$ の導手から取った非平方部分積には、
$p>n$ の奇付値が対数和 $\gg m$ だけ存在する。(1) により除いた対数和が $o(m)$ だからである。
逆に次数超で奇付値があれば当然非平方である。従ってこの導手族の付値行列を
$\mathbb F_2$ 上で見ると、次数以下の全行を除いても核は変わらない。
例えば $B=\lfloor L^{9/10}\rfloor$ は対象になる。開始閾値の有効な計算はしていない。

全積が平方なら、このような部分積の奇付値は補集合にも同時に現れる。
**未解決**なのは、指定した残余根でそのような非平方部分積を確保し、
次数超で補集合がすべての奇付値を共有する可能性を排除することである。
(2) もこの相殺を排除しない。特に $d=n$ だけでも平方になり得るかどうかは本稿では決まらない。

## 6. 有限検算

Python 3.12.16、SymPy 1.14.0 で次を実行した。

```sh
python3 Yamamura/Research/check_harmonic_fibre_degree.py
lake build Yamamura.Research.HarmonicFibreDegree
python3 scripts/verify.py --report .lake/row.json
```

* 奇数 $3\le d\le501$ で奇位数の全 11,786 単元を数え、各 $y$ について
  相対位数 $j$ の個数と (6) の重みを分数で照合した。
* 素数 $3\le p\le127$、$2\le w\le b<p$ の全 66,868 組で行の最大公約多項式を計算した。
  非定数となる 23 組では $X^w$ の代入による整除と、重複因子を除いた次数に対する
  二つの行数上界を検査した。任意の $w$ を含む多項式の検算であり、
  実際の終結式での奇付値を数えたものではない。

## 7. 補遺　導手ごとの重複を数えて対数の損失を除く

初稿と並行して提出された [#1002 §3](https://github.com/porarrirr/yamamura-conjecture/blob/08b6a290fc92154af096780b0176c62fccab644c/research/strategies/odd-order-support.md)
の素数の走査を使うと、(4) から次の強化が得られる。ここも紙上の候補である。
$0<\epsilon<1/2$ を固定すると
$$
 \boxed{\quad
 \sum_{n/d\le m^{1/2-\epsilon}}\frac d n S_d\ll_\epsilon\frac m L,
 \qquad
 \sum_{1<d\mid n}\frac d n S_d\ll\frac m{\sqrt L}.\quad}                \tag{11}
$$
特に $B\le m^{1/2-\epsilon}$ で $\sum_{n/d\le B}S_d\ll_\epsilon Bm/L$。
#1002 の和集合に対する評価と異なり、(11) は一つの素数が複数の導手で奇付値なら
**各導手で別々に**数え、異なる余因子の大きさも一つの和に含める。
§5 の仮定の下では、絶対定数 $\kappa>0$ を十分小さく取れば
$B\le\kappa L$ で同じ平方類の保存が従う（例えば $\epsilon=1/4$ を固定）。

### 7.1. 使う走査評価

根基 $R$ を固定して $M=\prod_{r\mid R}r^{a_r}$ とし、
この節の $J=M/R,\ l=\log M,\ U=R/\varphi(R),\ r_*=\max_{r\mid R}r$ と置く。
§4 の $W_*,\gamma_*,t_*$ を使い、$s=\omega(\gamma_*)$ とする。
$M<\sqrt m$ の分は (4) により合計 $m^{1/2+o(1)}+O(m^{1-\delta+o(1)})$ で十分。
以後 $l\ge L/2$ とする。

#1002 (4a) で Euler 積を固定回数だけ余分に掛けると、任意の固定整数 $h\ge0$ に対して
$$
 U^h \log(2\gamma_*r_*)\ll_h 2^s V^{h+1},\qquad
 V=1+e_R+\log J+\log t_*+X,\qquad
 \Pr(X>x)\ll e^{-x}\quad(x\ge0)                                    \tag{12}
$$
となる。同じ $X\ge0$ が使える。依存する議論を記す。

$R$ の素因数を昇順に読み、$\gamma_*$ を割るものに印をつける。
印が $i$ 個までの積を $P_i$ とする。固定した試行値 $t$ が $t_*$ に等しければ、
次の印までその印を含めて、局所位数は $T_i=tJ^2P_i$ を割る必要がある。
これは局所位数の素因数が現在の素数より小さいためである。
$h_r$ を $r-1$ の奇数部分とし、各試験の成功確率を
$a(r)=(h_r,T_i)/h_r$ とする。印の位置を確率変数として条件付けず、
仮に固定した印の列で必要となる試験の確率を上から合計する。

固定した接頭部に続く各終点の重みは、直前の印の次から終点までの $a(r)$ の積。
$a(r)\le1/A$ の終点の重みの和は $1/(A-1)$ 以下である。
実際、終点直前の積を $P$ とすると $(A-1)Pa(r)\le P-Pa(r)$。
$a(r)=1$ の位置は $(e_R+1)\tau(T_i)$ 個以下で、それ以外は $a(r)\le1/2$。
従って印 $i$ 個の接頭部の総重みは
$H_i=\prod_{j<i}(1+(e_R+1)tJ^2 2^j)$ 以下。
$A_i=1+e^x(1+t)^2(i+1)^2 H_i$ とすると、次の印までのどこかで
$a(r)\le1/A_i$ となる確率は、その位置を仮の終点にして $H_i/(A_i-1)$ 以下。
最後の印以降も含む。$i,t$ で和を取れば $O(e^{-x})$ となる。
実際の経路のすべての試験がこの下限を上回る $x\ge0$ の下限を $X$ として
$x=X+1$ を使う。

このとき段階 $i$ の素数は
$\log r\le\log P_i+C(i+1)^2 V$ を満たす。
また $h_r/(h_r,T_i)$、$(h_r,T_i)$、$v_2(r-1)$ で $r$ が決まるので
各段階の個数は $\exp(C(i+1)^2 V)$ 以下（$C\ge1$ を大きく取る）。
$\log P_b\le2C(b+1)^4 V$ を満たす最後の $0\le b\le s$ を選ぶ。
段階 $i>b$ では各 $\log r\ge(\log P_i)/i>2C(i+1)^3 V$ なので、
後半の逆数和は有界。前半の個数は $(b+1)\exp(C(b+1)^2V)$ 以下であり、
Mertens の積をその個数以下の素数に使えば $U\ll(b+1)^2V$。
一方、$\log P_{i+1}\le2\log P_i+C(i+1)^2V$ を $b$ から繰り返して
$\log(2\gamma_*r_*)\ll 2^{s-b}(b+1)^4 V$。
$(b+1)^{2h+4}2^{-b}$ が有界なので (12) が成立する。

### 7.2. 導手の指数に関する平均

固定した $R$ で (4) の主項の和を $M$ で割る。
各 $y$ について $b_r$ を §4 と同様に選ぶ。
$1/t$ に伴う係数に、約数和の上界 $U$ を掛けた量は
$$
 U\,2^{-e_R}\prod_{r\mid R}\frac{a_r}{r^{a_r-1}}\mathbb E_b(1/t)
 \ll \frac{U^2}{J^{1/4}2^{e_R}\tau(\gamma_*) t_*}.                    \tag{13}
$$
実際 §4 の (9) で $\tau(g)$ に置き換える直前に止め、$J$ の一部を残す。
$a\ge2$ では $2a^2/r^{3(a-1)/4}\le1$ が十分大きな素数で一様に成り立ち、
残りの有限個の素数では各々有界。$a=1$ は (9) と同じである。

まず (11) の左側を扱う。$a_r=1,\ r\nmid\gamma_*$ の素数集合を $E$ とする。
これらの $b_r$ は $1/t$ に影響しない。余因子の条件は
$\sum_{r\in E,\ b_r=1}\log r\le(1/2-\epsilon)l$ を要求する。
実際 $n/d=(m/M)^2 M^2/d$ である。従って (13) にこの事象の確率を掛けられる。
その確率は
$$
 \ll_\epsilon \frac{\log(2\gamma_*r_*)+\log J}{l}.                    \tag{14}
$$
$\log\gamma_*+2\log J\ge\epsilon l$ なら自明。それ以外では
$\sum_{r\in E}\log r\ge l-\log\gamma_*-2\log J>(1-\epsilon)l$。
各 $b_r$ は独立な二択なので平均と閾値の差は $\epsilon l/2$ 以上、
分散は高々 $l\log r_*/4$。Chebyshev の不等式で (14) が従う。

(12) で $h=3$ とし、$\log J$ の項には
$U^3\ll2^s V^4$ を使う。(13), (14) の積は
$$
 \ll_\epsilon \frac{1}{Ul}
       \frac{V^5}{J^{1/4}2^{e_R}t_*}
$$
となる。最後の分数は $O(1+X^5)$ なので期待値は有界。
$M/U=\varphi(M)$、$\sum_{M\mid m}\varphi(M)=m$ より最初の評価を得る。

### 7.3. 全導手の場合

$k_R<\sqrt l$ なら $l\le\log J+k_R\log r_*$ から
$U^3\sqrt l\ll 2^s V^5$ が (12) で従う。
(13) の期待値は $O(1/(U\sqrt l))$ である。

$k_R\ge\sqrt l$ の場合、$t_*>l$ または $\tau(\gamma_*)>l$ では
(13) と $U\ll\log l$ だけで十分。
残りの $g$ は §4 と同じ数え方で $\exp(O((\log l)^2))$ 通り。
$2^{e_R}\tau(g)<k_R/2$ となる確率は §4 の独立性から
$\ll\exp(-c\sqrt l)$ で、その寄与は無視できる。
それ以外では $k_R\le2^{e_R+1}\tau(\gamma_*)t_*$。
(12) の $h=6$ と $l\le\log J+k_R\log r_*$ より
$$
 U^6 l \ll 2^{e_R} \tau(\gamma_*)^2 t_* V^8 .
$$
平方根を取って (13) に代入すると
$\ll (U\sqrt l)^{-1} V^4/(J^{1/4}2^{e_R/2}\sqrt{t_*})$。
期待値を取り、再び $\varphi(M)$ を合計すれば (11) の右側が従う。
いずれも小さい導手の重みを取り除けるという結論ではない。
