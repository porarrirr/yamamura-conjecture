# 調和トレース格子の体積下界と、下層から作る小素数での検査

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) の `odd-prime-witness` に関する紙上の結果。
[突出の稿 §1](../failures/harmonic-dominant-depth.md) の第 $d$ 逐次極小について、
全ての $S$ で無条件に $\mu_S\ge(1-o(1))\sqrt{nL}$ を得る。
従来の $\sqrt{L/n}$ から約 $n$ 倍になるが、$\log L$ の係数はまだ $1/2$ である。
通常の高次トレースを一律に割る整数の限界も示す。

下層を伴う場合には、**下層ノルムと、次数 $q$ 未満の調和和の小素数での値**だけに課す
十分条件 (6) を与える。これが成立すれば $\log\mu_{S_L}\ge\log L-2q$ が十分大きい $q$ で従う。
条件に違反する上層剰余の割合は、下層と第一帯域を固定しても $\exp(-(6/5-o(1))dq)$ 以下である。
実際の調和和がこの例外を避けることは未証明であり、$q$ に関する密度の結論もない。

## 1. 体積を用いた一様下界

$q$ は奇素数、$n=q^2$、$d=n-q$、$L=\operatorname{lcm}(1,\ldots,n)$、
$A=L(1+\sum_{j=1}^n X^j/j)$、$R_e=|\operatorname{Res}(\Phi_e,A)|$。
$K=\mathbb Q(\zeta_n)$、$O=\mathbb Z[\zeta_n]$、$a=A(\zeta_n)$、
$E=\mathbb Q(\theta)$、$A(\theta)=0$ とする。
[OddSquare.irreducible](../../Yamamura/Research/OddSquareGalois.lean) より $[E:\mathbb Q]=n$。
$y$ は位数 $n$ の点を走る。$u_y$ は $\zeta_n\mapsto y$ での $u$ の像とする。
$$
 e_y(T)=\frac{A(y)-A(T)}{y-T},\qquad
 \mathcal T(u)=\sum_y u_y e_y(\theta),\qquad
 \Lambda_S=\mathcal O_E\cap\mathcal T(O[1/S]).
$$
$S$ は $p>n$ の素数集合とし、$\mu_S$ は全複素埋め込みの絶対値の最大で測る。
[格子の決定 §1](harmonic-lattice-equivalence.md) の記号で
$$
 I_S=\prod_{p\in S}\prod_{P\mid p} P^{\lfloor v_P(a)/2\rfloor},\quad
 m_S=\mathcal N I_S,\qquad \mathcal N=\text{絶対イデアルノルム}.
$$
次の有限形が成立する。
$$
 \boxed{\displaystyle
 \mu_S\ \ge\ \sqrt{n L}\;q^{-(q+1)/(2d)}
                 \left(\frac{R_n}{m_S^2}\right)^{1/(2d)}.}        \tag{1}
$$
実際 $I_S^2\mid(a)$ なので括弧内は正整数である。

**証明。** $x_j=\mathcal T(u_j)$ を独立な $d$ 元とする。トレース積は
$$
 \operatorname{Tr}_E(x_i x_j)
   =-Ln\operatorname{Tr}_K\left(\frac{a u_i u_j}{\zeta_n(\zeta_n-1)}\right).
$$
これは $A'=L\Phi_q\Phi_n$ により $\sum_t e_y(t)e_z(t)=-\mathbf1_{y=z}A(y)A''(y)$ と
$A''(y)=Ln/(y(y-1))$ が成り立つためである。$t$ は $A$ の全根を走る。
上記の格子の決定により $u_j\in I_S^{-1}$。従って $u_j$ のべき基底での係数行列の
行列式絶対値は $1/m_S$ 以上である。べき基底の埋め込み行列の行列式絶対値の二乗は
$|\operatorname{disc}K|=n^d/q^q$。実際 $\Phi_n'(y)=ny^{-1}/(y^q-1)$ の積を使えばよい。
$|N(1-\zeta_n)|=q$ だからトレース積の行列式絶対値は
$$
 \ge (Ln)^d\frac{n^d}{q^q}\frac{R_n}{q m_S^2}.
$$
一方、$x_j$ の埋め込みを列に並べた $n\times d$ 行列を $C$ とすると、
Cauchy–Binet と Hadamard から
$|\det(C^{\mathsf T}C)|\le\det(C^*C)\le n^d\prod_j\|x_j\|_\infty^2$。
これで (1) が出る。従って最初の $d$ 個の逐次極小の幾何平均にも同じ下界が成立する。□

## 2. 高次トレースの共通因子の限界

$2\le k\le d-\lfloor n/2\rfloor+1$ とする。
$\operatorname{Tr}_E(x_1\cdots x_k)$（各 $x_i\in\Lambda_S$）の最大公約数を $D_k$ とすれば
$$
                         0<D_k\mid L n^{k+1}.                   \tag{2}
$$
この範囲で一律の整数整除と $|\operatorname{Tr}|\le n\mu_S^k$ だけから得られる下界は、
非零性まで確保できても $L^{1/k}n$ 以下である。特別に選んだ入力、行列式や
複数のトレースの差に対する整除にはこの制限を課さない。

**証明。** 相異なる $y,z_1,\ldots,z_{k-2}$ を選ぶ。
$$
 \sum_t e_y(t)^2\prod_i e_{z_i}(t)
 =-A(y)A''(y)\prod_i\frac{A(z_i)}{z_i-y}.                     \tag{3}
$$
実際 $e_w(t)=A(w)/(w-t)$ を使って右辺を得る。部分分数の単純極は
$\sum_t(w-t)^{-1}=0$ により全て消え、二重極だけが残る。
$\mathcal T(\zeta_n^j)$ は格子に入り、$\sum_{j=0}^{n-1} y^{-j}\mathcal T(\zeta_n^j)(t)=n e_y(t)$。
よって (3) の左辺に $n^k$ を掛けたものは $D_k O$ に入り、非零である。

$p\ne q$ の上で $A(w)$ が単元となる相異なる点を $k-1$ 個選べる。
$p>n$ なら消滅点は重根なので高々 $\lfloor n/2\rfloor$ 個。
$p\le n$ なら最大の $p$ 冪 $P\le n$ を用いて還元は $X^P$ の次数 $\lfloor n/P\rfloor$ の
非零多項式で、$P\ge2$、$w\mapsto w^P$ は単射である。異なる点の差も単元で、
(3) の付値は $v_p(L)$ となる。$q$ では $A(w)\equiv L/n\bmod qO$ は単元であり、
(3) の付値は $v_q(Ln)$ 以下。正規化 $v_q(q)=1$ で $n^k$ の分も加えて (2) を得る。□

## 3. 下層だけから試験元を指定する

$S_L=\{p\equiv1\bmod n:p\mid R_q\}$ とする。$q\le x=o(n)$ を取り、
$$
 M=\prod_{x<p\le n}p,\quad H=L\left(1+\sum_{j=1}^n1/j\right),\quad
 T=2dx .
$$
積は素数に限る。次の範囲の整イデアル $J$ を全て使う。
$$
 \operatorname{supp}J\subseteq\{P:P\mid p,\ p\in S_L\},\qquad
 T\le s_J=\log\mathcal N J\le T+\log R_q .                       \tag{4}
$$
各 $J$ に対し、上層の値を参照せずに一つだけ
$$
 0\ne b_J\in J^{-2},\qquad \|b_J\|_\infty\le 2d\exp(-2s_J/d)
$$
を選ぶ。実際 $J^{-2}/O$ の $(\mathcal NJ)^2$ 個の代表をべき基底の単位立方体に取り、
各辺を $\exp(2s_J/d)$ 未満の最大整数に等分する。同じ小箱の二代表の差が使える。
$J$ の指定に $p\in S_L$ での上層消滅点やその桁を用いない。$b_J$ は法 $M$ で還元できる。

$O/MO$ の元 $r$ を次の中国剰余で作る。
$$
 r\equiv (L/p)\sum_{i=1}^{\lfloor n/p\rfloor}
                      \frac{(\zeta_n^p)^i}{i}\pmod{pO}\qquad(x<p\le n).       \tag{5}
$$
$p>q$ なので $p^2>n$ であり、この式は $r=a\bmod MO$ を与える。
$D_M(w)$ は $w\in O/MO$ のべき基底 $1,\ldots,\zeta_n^{d-1}$ の各係数の
法 $M$ での絶対最小剰余の最大とする。十分条件は
$$
 \boxed{\displaystyle
     D_M(b_J r)>4d H\exp(-2s_J/d)\qquad\text{全ての (4) の }J.}               \tag{6}
$$
これは有限な整数計算であり、不等式は $d$ 乗して比較できる。上層ノルムも、
上層で $p>n$ における $A$ の評価も入力に要らない。
例えば (5) は $x$ 以下の素因数だけを持つ分母の項を全て見落とす。
定数係数を含むそれらの項は全体の高さと下層の指定にだけ入る。

**含意。** もし $\log m_{S_L}\ge T$ なら $I_{S_L}$ の素イデアル因子を重複込みで
一つずつ掛け、初めて $T$ に届いた積 $J$ を取る。完全分解により一回の増分は
$\log p\le\log R_q$ であり (4) を満たす。$J^2\mid(a)$ なので $b_J a\in O$、
全埋め込みで絶対値は $2dH\exp(-2s_J/d)$ 以下。$w\in K$ のべき基底係数は
$$
 [\zeta_n^j]w=\frac1n\sum_{y}w_y
              (y^{-j}-y^{-(d+(j\bmod q))}),\qquad 0\le j<d .
$$
これは下層と 1 からの寄与が差で消える Fourier 反転である。係数絶対値は
$2\|w\|_\infty$ 以下となり、$b_J a$ を還元すると (6) に反する。

従って (6) なら $\log m_{S_L}<2dx$。
[調和和の積分表示](harmonic-isolated-contact.md) から
$\Re(A(y)/L)\ge1-\log 2$（$\Re(y/(1-uy))\ge-1/(1+u)$）なので、
(1) は
$$
 \mu_{S_L}\ge L\sqrt{n(1-\log 2)}\;q^{-(q+1)/(2d)} e^{-2x} .              \tag{7}
$$
$x=q$ なら冒頭の結論になる。また
[#897 §5](https://github.com/porarrirr/yamamura-conjecture/blob/7976cf259c6cfd41d958361c323be35058cc4b31/research/strategies/fully-split-surplus.md)
の $B=2^{\omega(q-1)-1}=n^{o(1)}$ に対して $x=n/(B\log n)$ でも、
十分大きい $q$ で $x\ge q$、(5) は次数 $B\log n$ 以下、(7) は目標精度となる。
[孤立点の稿 (2a)](harmonic-isolated-contact.md) のうち下層を伴う突出は
$J'(S_L)\le2\log m_{S_L}<4dx$ となる。上層同士の衝突には結論しない。

## 4. 条件 (6) に失敗する剰余の個数

$x<p\le5x$ の素数の積を $F$ とする。十分大きい $q$ なら $5x<n/2$。
$S_L$ と全試験元を固定し、さらに $r\bmod (M/F)O$ を任意に固定してよい。
このとき残る $F^d$ 通りの $r$ のうち、(6) に失敗する割合は
$$
              \le \exp\bigl(-(6/5-o(1))dx\bigr).                            \tag{8}
$$
下層の値を各 $p\mid F$ で指定しても上層剰余を全て動かせる。
実際 $\Phi_q,\Phi_n$ は法 $p$ で互いに素である。
例えば整数多項式への変更 $(X^q-1)W(X)$ は下層値を標数零で変えず、
$X^q-1$ は各 $p\mid F$ の上層で単元である。$W$ の係数を $M/F$ の倍数にしてよい。
この自由度に高さ・微分・調和係数の制限は課していない。

**証明。** 素数定理より
$$
 \log F=(4+o(1))x,\qquad
 \log(L/M)=\vartheta(x)+\sum_{j\ge2}\vartheta(n^{1/j})
            =x+q+o(x)\le (2+o(1))x .
$$
$\vartheta$ は素数の対数和である。$\log R_q\le(q-1)\log H\le(1+o(1))dq$
なので (4) では $2dx\le s_J\le(3+o(1))dx$。

一つの $J$ を固定する。法 $F$ の $b_J$ 倍写像の核の大きさは
$$
 \le\mathcal N((b_J)J^2)\le (2d)^d .
$$
実際 $J$ は $F$ と互いに素で、$F$ は平方因子を持たず、各 $p\mid F$ は $K$ で非分岐。
各剰余体で $b_J$ が零ならその剰余体の大きさが核の位数に掛かり、
同じ因子が整イデアル $(b_J)J^2$ のノルムを割る。最後の上界には全埋め込みの積を使った。

$E_J=4d H\exp(-2s_J/d)$ とおく。出力 $b_J r$ の各係数は法 $M/F$ で固定されている。
$[-E_J,E_J]$ 内のその剰余類の整数は高々 $1+2E_J F/M$ 個である。
従って固定した $J$ での失敗率は
$$
 (2d)^d\left(1/F+2E_J/M\right)^d
 \le\exp\bigl(2dx-2s_J+o(dx)\bigr).                            \tag{9}
$$
ここで $-4x\le2x-2s_J/d+o(x)$ を使った。誤差は $J$ に一様である。

候補の合計には下層の小ささと完全分解を同時に使う。
$h=|S_L|\ll n^{3/2}/\log n$ とし、小さい順に $p_i$ とすると $p_i\ge1+in$。
$\sigma=2/5$ として、(4) の範囲を外し同じ素点集合に支えられた全整イデアルまで広げると
$$
 \log\sum_J (\mathcal NJ)^{-\sigma}
 =-d\sum_{p\in S_L}\log(1-p^{-\sigma})
 \ll d n^{-2/5} h^{3/5}
 \ll d q/(\log n)^{3/5}=o(dx).
$$
よって (9) の総和は
$\exp(2dx-(2-\sigma)T+o(dx))$ 以下となり、(8) を得る。□

**何が残るか。** (8) の例外集合は、$p>5x$ での剰余を全て実際の (5) に固定しても小さい。
しかし $x<p\le5x$ でも実際の入力は (5) の一通りに決まる。
とくに $x=q$ なら各点で $q$ 項未満しかなく、独立一様な $d$ 係数として数える根拠はない。
残る具体的な問題はこの短い和の列について、各 $b_J$ で少なくとも一係数に (6) の大きさを出すこと。
(8) はその十分条件の制約の強さを測る。上層ノルムと下層ノルムの互いに素性も、
上層の平方因子の実測値もこの試験の仮定に含めていない。

## 5. 整数演算での検算

[専用コード](../../Yamamura/Research/check_harmonic_lattice_lower_bound.py) は
[先行の整数演算](../../Yamamura/Research/check_harmonic_repeated_depth.py) を使用する。
リポジトリ直下で Python 3.14.5、標準ライブラリだけで次を実行した。

```sh
python3 -B Yamamura/Research/check_harmonic_lattice_lower_bound.py
```

* $3\le q\le31$ の全10素数で $x=q$ とし、(5) を CRT で合成したものを
  $A$ のべき基底での剰余と照合した。
* $q=5$ では $751\mid R_q$。$p=751$ 上の全20素点 $P$ について $J=P^{31}$ を検査した。
  $20\cdot10<31\log751<20\cdot10+\log R_q$ で (4) に入る。
  $M=7436429$、$D_M(b_J r)$ は最小 $3279673$、最大 $3716743$ で、全て (6) の不等式を満たした。
  別途、上層に法 $751$ の消滅がないことも直接確認した。
  他の候補イデアル全てを検査したわけではない。
* 証明書は $m=751^{62}$ と原始根 $z\bmod m$ について
  $v_i=z^{-i}-z^{-(d+(i\bmod q))}$ とし、$v/v_0\bmod m$ と
  $m e_1,\ldots,m e_{d-1}$ を行とする格子の LLL（SymPy 1.14.0）で見つけた。
  コード中の整数 $c$ から $cv/v_0$ の絶対最小剰余列を復元し、$m$ で割って $b_J$ を作る。
  他の19点で分子が法 $m$ で零となることと、係数絶対値和による大きさを直接検査した。
  他の $J$ には Galois 共役を使う。検証に LLL の正しさは要らない。

(1)、(2)、(6) からの含意、(8) は紙上の証明であり、Lean による形式化は行っていない。
