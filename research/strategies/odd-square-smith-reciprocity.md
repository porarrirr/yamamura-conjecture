# 奇平方次数で最大の Smith 不変因子を消す

[親 issue #1](https://github.com/porarrirr/yamamura-conjecture/issues/1) の
`target` に向けた数学的研究。経路は未選定。
[円分体の相互法則 #689](https://github.com/porarrirr/yamamura-conjecture/blob/9d9db3af3603a3fa27f7a629ce87507d82922b43/research/strategies/cyclotomic-uniformizer-reciprocity.md)
の負符号を、全導手を合わせた有限加群の不変因子に移す。
[判別式と群の同値 #796](https://github.com/porarrirr/yamamura-conjecture/blob/4fafec407a57c49a87e9e27fb822d365e5db8242/Yamamura/Research/OddSquareGalois.lean)
を最後に使う。以下は非平方性の十分条件で、全称命題は未解決である。

## 主張

$m\ge 3$ を奇数、$n=m^2$、$M\le n$ を最大の 2 冪とする。
以下では #796 で残る $3M/2<n<7M/4$ を扱う。
$F_n=1+\sum_{k=1}^n X^k/k$、$L=\operatorname{lcm}(1,\ldots,n)$、
$A=LF_n$ とおく。各 $1<d\mid n$ に対し $z_d$ を原始 $d$ 乗根とし、
$$
 R=\prod_{1<d\mid n}\mathbb Z[z_d],\qquad N=n-1
$$
の各成分のべき基底を合わせる。$P$ を $(A(z_d))_d$ 倍の整数行列とする。
$B$ は次の元の乗法行列で、指定しない成分は 1 とする。

* $n$ に異なる二つ以上の素因数があれば、任意の平方因子を持たない合成数 $d\mid n$ を一つ選び、
  第 $d$ 成分を $1-z_d^{u_d}$ とする。
* $n=q^{2h}$ が素数冪なら、$2\le i\le 2h$ を一つ選び、$d=q,q^i$ の二成分を
  それぞれ $1-z_d^{u_d}$ とする。

各 $u_d$ は $d$ と互いに素な任意の整数で、独立に選べる。

$\Delta_i$ を $P$ の $i$ 次小行列式の最大公約数、$\Delta_0=1$ とする。
次の量には $\det P$ を使わない。
$$
 t_j=\frac{\Delta_{N-j+1}}{\Delta_{N-j}}\quad(2\le j\le N),\qquad
 t_{N+1}=1,\qquad g_j=t_j/t_{j+1}\quad(2\le j\le N).
$$
$j=1,\ldots,N$ で $E_j$ を、行 $I$、列 $J$ に
$(-1)^{\sum I+\sum J}\det P_{J^c,I^c}/\Delta_{N-j}$ を持つ行列とする。
成分の最大公約数は 1 なので、成分の整数線形結合 $\ell_j$ で $\ell_j(E_j)=1$ となるものが取れる。
$$
 a_j=\ell_j((\bigwedge^j B)E_j),\quad a=a_1,\qquad
 Y=\prod_{\substack{3\le j\le N\\j\ \mathrm{odd}}}g_j,\qquad
 T=\prod_{j=2}^N\left(\frac{a_j}{g_j}\right).
$$
記号は Jacobi 記号で、分母 1 では 1 とする。$Y=bc$ と分け、
$b$ に $a$ を割る素数の冪をすべて集める。すなわち $c=Y$ から始め、
$\gcd(c,|a|)>1$ の間その最大公約数で $c$ を割り、最後に $b=Y/c$ とする。

**定理**　$D_n=\operatorname{disc}(F_n)$ が有理数の平方なら、上のすべての選択で
$$
 \boxed{\quad b\text{ は平方}\qquad\text{かつ}\qquad
 S:=\left(\frac{a}{c}\right)T=-1.\quad} \tag{1}
$$
特に、どれか一つで $b$ が非平方または $S=+1$ なら
$D_n\notin\mathbb Q^{\times2}$ かつ $\operatorname{Gal}(F_n/\mathbb Q)\simeq S_n$。

$Y\mid t_3$ である。$Y$ が平方なら $S=T$ で、$E_1$ も不要になる。
特に $t_3=1$ の場合、判定に使うのは $(a_2/t_2)$ 一つである。
この場合にも $t_2$ が平方である必要はない。
ここでの利点は最大不変因子の素因数や付値を仮定せず、同じ深さの根も扱えることにある。
小行列式の列挙が行列式計算より高速だという主張はしない。

## 1. 入力となる一つの負符号

$G=F_n'=1+X+\cdots+X^{n-1}$ はモニックで、$n\equiv1\pmod8$ より
$$
 W=\det P=\operatorname{Res}(G,A)=\prod_d N_{\mathbb Q(z_d)/\mathbb Q} A(z_d),
 \qquad D_n=\left(\frac{m}{L^{N/2}}\right)^2 W. \tag{2}
$$
実際、$A$ は法 2 で $X^M$ なので各成分は 2 進単元であり、複素共役を組にすると $W$ は正の奇数である。
ここで評価写像が整数上同型であるとは仮定しない。積環 $R$ は最初から最大整環の積として取った。

$H=R/AR$ とする。混合導手では $\Phi_d(1)=1$ より $B$ は単元である。
素数冪次数では $A\equiv (L/n)X^n\pmod q$ より $q\nmid W$。
この場合も $B$ は $H$ 上の自己同型を与える。
$\mathfrak p$ を各成分の奇素イデアル、$\chi_{\mathfrak p}$ をその剰余体の二次指標とすると
$$
 \prod_{d}\prod_{\mathfrak p\mid A(z_d)}
  \chi_{\mathfrak p}(B_d)^{v_{\mathfrak p}(A(z_d))}=-1. \tag{3}
$$

#689 のうち必要な計算を記す。二次 Hilbert 記号の積公式を使う
（[Milne, Class Field Theory](https://www.jmilne.org/math/CourseNotes/CFT.pdf), Ch. VI）。
奇素点で $B_d$ が単元なら局所記号は (3) の因子である。
素数冪次数で選んだ二成分の $q$ 上では $B_d$ は素元で、局所記号は共に
$\chi_q(L/n)$ となり相殺する。複素素点の寄与は 1。

2 上の各非分岐局所体で Frobenius を $\sigma$ とし、
$\lambda(v)=\overline{(v^2/\sigma(v)-1)/2}$ とおく。単元同士の記号は
$(-1)^{\operatorname{Tr}(\lambda(v)\lambda(w))}$ である。
実際 Teichmüller 部分は平方で、$v=1+2x,w=1+2y$ に帰着する。
$x$ が単元なら $\sqrt v-1$ は Eisenstein 多項式の根で整基底を与える。
ノルムが $w$ の元 $r+s\sqrt v$ は整で $r-s\equiv1\pmod2$、法 4 で $s-xs^2\equiv y\pmod2$ を得る。
逆にこの式は Hensel で持ち上がり $r=1+s$ とできる。$x$ が非単元のときも後者は常に可能である。
従って条件は $\operatorname{Tr}(\bar x\bar y)=0$ であり、$\lambda(v)=\bar x^2$ より公式を得る。

$z=z_d$, $w=z^{u_d}$, $e=(L/M-1)/2\bmod2$ と書く。
$MF_n$ に法 4 で残る指数は $M/2,M,3M/2$ だけなので、
$$
 \lambda(A(z))=e+z^M+z^{-M},\qquad \lambda(1-w)=w/(1+w).
$$
全 2 進素点のトレースを足すと原始 $d$ 乗根をちょうど一度ずつ数える。
逆元の対で後者の和は 1、前者は不変である。
$M$ 乗が原始根を置換し、その総和は $\mu(d)$ だから符号の指数は
$e\varphi(d)/2+\mu(d)\pmod2$。
混合平方自由導手では奇数であり、$q,q^i$ では $\varphi(q)/2$ と
$\varphi(q^i)/2$ の偶奇が同じで $\mu(q)+\mu(q^i)=-1$ となる。
積公式から (3) が従う。

## 2. 全導手にまたがる重なりを一度に数える

証明中だけ $t_1=W/\Delta_{N-1}$、$g_1=t_1/t_2$ を使う。
整数上の Smith 標準形を降順に $UPV=D=\operatorname{diag}(t_1,\ldots,t_N)$、
$t_{j+1}\mid t_j$ と書く。$U,V$ は整数上可逆。
$T'=UBU^{-1}$、$S'=V^{-1}BV$ とすると $PB=BP$ より $T'D=DS'$。
従って両者の左上 $j$ 次正方部分の行列式は等しい。これを $\beta_j$ とする。
行 $r>j$、列 $s\le j$ で $S'_{rs}=(t_s/t_r)T'_{rs}$ は $g_j$ の倍数である。

奇素数 $p\mid W$ を固定し、$H$ の $p$ 一次部分を $H_p$ とする。
$k\ge1$ について $p^{k-1}H_p/p^kH_p$ に残る座標は
$v_p(t_j)\ge k>v_p(t_{j+1})$ を満たす $j$ に対する先頭 $j$ 個である
（零空間は除く）。この空間上の $B$ は $T'$ の左上部分で表される。
従って $p\mid g_j$ なら $p\nmid\beta_j$ であり、この行列式は
$v_p(g_j)$ 回現れる。

同じフィルトレーションを $R$ 加群の組成列に細分する。
各 $\mathbb Z[z_d]/\mathfrak p$ は $v_{\mathfrak p}(A(z_d))$ 回出現する。
その上の $B$ の $\mathbb F_p$ 行列式は剰余体ノルムなので、Legendre 記号を取ると
$\chi_{\mathfrak p}(B_d)$ となる。行列式の乗法性で (3) は
$$
 \prod_{j=1}^N \left(\frac{\beta_j}{g_j}\right)=-1 \tag{4}
$$
に等しい。分岐点でも、同じ有理素数が複数の導手に現れてもこの計数は変わらない。

## 3. 最大不変因子を計算しない方法

逆行列の小行列式の公式から
$$
 E_j=\frac{W}{\Delta_{N-j}}\bigwedge^j P^{-1}
 =(\bigwedge^j V)\operatorname{diag}_{|I|=j}
 \left(\frac{t_1\cdots t_j}{\prod_{i\in I}t_i}\right)(\bigwedge^j U).
$$
対角成分はすべて整数で、$I=\{1,\ldots,j\}$ のとき 1、それ以外では
少なくとも一つの $s\le j$ が $r>j$ と入れ替わり $g_j$ の倍数となる。
一方 $S'$ は法 $g_j$ で先頭 $j$ 座標の張る部分を保つ。
その最上外冪での作用は $\beta_j$ 倍だから
$$
 (\bigwedge^j B) E_j\equiv \beta_j E_j\pmod{g_j}.
$$
$\ell_j$ を適用すれば $a_j\equiv\beta_j\pmod{g_j}$。
特に $g_1$ が未知でも $a$ を選べる。(4) より
$$
 \left(\frac{a}{g_1}\right)T=-1,\qquad
 W=\prod_{j=1}^N g_j^j=b(g_1c) Z^2,\qquad
 Z=\prod_{j=2}^N g_j^{\lfloor j/2\rfloor}. \tag{5}
$$
第 1 式より $\gcd(a,g_1)=1$。従って $\gcd(b,g_1 c)=1$ である。
(2) で $D_n$ が平方なら $b$ と $g_1c$ は別々に平方になる。
$\gcd(a,c)=1$ より $(a/g_1)=(a/c)$ となり (1) が従う。
$b$ の切り分けを省略して $(a/Y)$ を使うと、分母と分子に共通因子がある場合に誤る。

さらに平方の仮定なしに $(a/(g_1c))=-S$ が成り立つ。
$S=+1$ なら $v_p(g_1 c)$ が奇数で $(a/p)=-1$ となる素数 $p$ があり、
$p\nmid b$ なので $v_p(W)$ は奇数である。
特に $Y$ が平方ならこの $p$ で $v_p(t_1)>v_p(t_2)$ が成立する。
その最上層は一次元で、選択した導手のいずれかの剰余次数 1 の素イデアルに由来する。
実際それ以外では $B$ の作用は恒等で $(a/p)=-1$ に反する。
従って $Y$ が平方のとき、共通の導手を持たない成分集合で
$S=+1$ を得るごとに、異なる奇付値の有理素数を得る。

最後に #796 の `Yamamura.Research.OddSquare.galois_iff` の逆向きに (1) の対偶を代入する。
仮定 $3\le m$ のもとで交代群を含むことは同 PR の証明が与える。

## 3a. 導手ごとの追加条件と、一次元の判定

(3) の右辺が既知の符号 $\eta$ である任意の乗法行列で $H$ 上可逆なものにも同じ証明が使える。
その場合は (1) の右辺が $\eta$ になる。例えば次の各行列を一つの導手 $d$ だけに作用させる。

* 全 $d$ で $(1-z_d^u)/(1-z_d)$, $\gcd(u,d)=1$ に対して $\eta=1$。
  これは整数環の単元であり、二つの 2 進符号の指数の差は 0 である。
  $d$ が素数冪で次数の他の素因数がある場合にも、分岐点の寄与を (3) の左辺に含めればよい。
* 素因数が二つ以上の $d$ で $1-z_d^u$ に対して $\eta=(-1)^{\mu(d)}$。
* $n=q^{2h}$ のときは $d=q^j$ 一つで $1-z_d^u$ に対して
  $\eta=\chi_q(L/n)(-1)^{e\varphi(d)/2+\mu(d)}$。
  従って $j=1$ と $j\ge2$ では反対の符号を要求する。
  このうち $h=1$ の導手別の条件については
  [#804](https://github.com/porarrirr/yamamura-conjecture/pull/804) も参照。

これらすべてに対し、最大不変因子を使わずに**同じ部分空間**で比較できる。
実際、$p$ を $v_p(Y)$ が奇数となる任意の素数とする。
$W$ が平方なら $v_p(g_1)$ は奇数なので、$E_1\bmod p$ の階数は必ず 1 である。
逆にこの階数が 2 以上なら、§3 の対角表示の第 2 成分が $g_1$ で、
その後の成分はすべて $g_1$ の倍数だから $p\nmid g_1$、従って $v_p(W)$ は奇数である。

すべての該当素数で階数が 1 の場合、$E_1\bmod p$ の像を $L_p$ と書く。
$B$ の $L_p$ 上の作用は $a\bmod p$ 倍で、$p\mid g_1$ より非零である。
従ってこの場合はすべての $B$ で $b$ は平方となり、残る条件は
$$
 T(B)\prod_{v_p(Y)\ \mathrm{odd}}
 \left(\frac{\det(B|_{L_p})}{p}\right)=\eta(B).
$$
左辺は $B$ の積について乗法的である。$T$ の各因子については §2 の層上の
行列式を使えば分かる。よって複数の $B$ による検査で Bézout 係数を選び直す必要はない。
この表現には $Y$ の奇付値の台が要るが、(1) だけを使うならその因数分解は不要である。

## 4. 二つの根が重なる実例

$n=25$ で $\Delta_{23}=31$, $\Delta_{22}=1$ となる。従って $Y=1$、$g_2=31$。
法 31 で消える根は $2,4$ で、いずれも位数 5 である。
$u_5=1$ では $(a_2/31)=(3/31)=-1$、$u_5=2$ では
$(a_2/31)=(45/31)=+1$ となる。後者で非平方性が従う。
これは一つの選択で条件を満たしても十分でないことの検算である。

以下は Python 3.14.5、SymPy 1.14.0 で `python3` に渡す検算コード。
$23$ 次小行列式は異なる二根のためすべて 31 の倍数である。
両次数とも一部の小行列式の最大公約数から逆の整除を確かめる。

```python
from math import gcd, lcm
from sympy import Matrix, Poly, ZZ, cyclotomic_poly, diag, legendre_symbol, symbols
x = symbols('x')
L = lcm(*range(1, 26))
A = Poly(L + sum((L//k)*x**k for k in range(1, 26)), x, domain=ZZ)
def block(d):
    f = Poly(cyclotomic_poly(d, x), x, domain=ZZ)
    columns, a = [], A % f
    for j in range(f.degree()):
        columns.append([a.nth(i) for i in range(f.degree())])
        a = (a * Poly(x, x)) % f
    return Matrix(columns).T
P = diag(block(5), block(25))
assert [(r, pow(r, 5, 31)) for r in range(1, 31)
        if pow(r, 25, 31) == 1 and A.eval(r) % 31 == 0] == [(2, 1), (4, 1)]
for k, expected in [(23, 31), (22, 1)]:
    rows = [[(i+j) % 24 for j in range(k)] for i in range(12)]
    assert gcd(*(int(P.extract(I,J).det(method='domain-ge'))
                 for I in rows[:4] for J in rows)) == expected
assert [legendre_symbol((1-2**u)*(1-4**u), 31) for u in (1, 2)] == [-1, 1]
```

## 5. 形式化の範囲と残る問題

[SmithReciprocity.lean](../../Yamamura/Research/SmithReciprocity.lean) は
スカラー合同からの取り出し `extract`、(5) の平方部分の分離 `tail_split`、
負符号と互いに素な分解からの `necessary` と `nonsquare` を証明する。
`nonsquare` の $r$ は $mZ/L^{N/2}$ とする。相互法則、Smith 標準形上の作用、
小行列式の合同、(2) の導出は紙上の証明である。
#796 の上記リビジョンと両モジュールをビルドした環境では次の式で接続できる。
ここで `hm : 3 ≤ m`、`hD` の左辺は `(truncatedLog (m ^ 2)).discr` で、
残りの引数は `nonsquare` と同じである。

```lean
  (OddSquare.galois_iff hm).mpr
    (SmithReciprocity.nonsquare hr hD hg hc hb ha hneg hfail)
```

最初の未解決点は、実際の $A$ について (1) が全選択で同時に成立する可能性を排除すること、
または成立する場合にも別の奇付値を得ることである。
[法 4 だけでは排除できない理由](../failures/odd-square-reciprocal-model.md) を参照。
