# 第2帯域の零点で整数終結式の付値 1 を証明する

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)・[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の形式化。
[先行する #801 の紙上の計算](https://github.com/porarrirr/yamamura-conjecture/blob/b34eec472e1e23a18ee932419c4827ce76f8ea26/research/strategies/band2-zero-fresh-digit.md)
のうち、素数が次数を割らず、消滅が一段で止まる場合を扱う。
[Lean コード](../../Yamamura/Research/OddSquareTameZero.lean)の名前空間は
`Yamamura.Research.OddSquare.TameZero`。

## 判定

奇数 $m\ge3$、$n=m^2$、$G=F_n'$、$A=\operatorname{lcm}(1,\dots,n)F_n$ とする。
素数 $p\ge5$ と整数 $e\ge1$ について

$$
 2p^e\le n<3p^e,\qquad p\nmid n,\qquad
 2^n+1\equiv0\pmod p,\qquad A(-2)\not\equiv0\pmod{p^2}
$$

なら $p$ は $\operatorname{Res}(G,A)$ をちょうど 1 回割る（`exact_one`）。
よって判別式は有理数の平方でなく（`Witness.nonsquare`）、ガロア群は
$S_n$ と同型である（`Witness.symmetric`）。判別式に戻すときに
平方因子がかかるため、付値 1 の対象は整数終結式である。
$m$ が素数なら第2帯域の範囲だけで $p\nmid n$ が従う。
この場合の平方性の必要条件が `prime_root_obstruction` である。

## 導手ごとの割り切れ方

$R_D=\operatorname{Res}(\Phi_D,A)$ と書く。$p\ge5$、$e\ge1$、
$2p^e\le n<3p^e$ とする。ここでは $p\mid n$ でもよい。
`conductor_dvd_iff` は $k\ge0$、$p\nmid d$ に対して

$$
         p\mid R_{p^k d}\quad\Longleftrightarrow\quad
         \operatorname{ord}_p(-2)=d
$$

を証明する。法 $p$ で $A$ の根は $0$ と $-2$ に限られ、
$\Phi_{p^k d}$ の根は原始 $d$ 乗根に限られるからである。
終結式を法 $p$ に移すと $A$ の次数が下がり得るが、円分多項式はモニックなので
余分な先頭係数は 1 となる。

従って $p\nmid n$ なら $n$ の約数のうち $p$ が現れる導手は高々一つである。
とくに $n>p-1$ なので最上層は常に単元である（`top_unit`）。
$n=q^r$ が素数冪なら第2帯域に $p=q$ は入れず、この単元性は無条件に従う
（`prime_power_top_unit`）。奇素数 $q$、$n=q^2$ では `prime_layers` が

$$
     p\nmid R_{q^2},\qquad p\mid R_q\quad\Longleftrightarrow\quad
     2^{q^2}+1\equiv0\pmod p
$$

を与える。零点が深くてもこの帯域での二層間の相殺は起こらない。
この判定だけでは $R_q$ の付値の奇偶は分からない。

紙上の帰結として、後者の零点では $q\mid p-1$ より $p>q$、従って $e=1$ が必要になる。
候補は $q^2/3<p\le q^2/2$、$p\equiv1\pmod{2q}$ を満たす $2^q+1$ の素因数に限られる。
逆にそのような素因数は $q$ が奇数なので $2^{q^2}+1$ を割る。

## 仕組み

法 $p$ で $A$ は $X(X+2)$ の $p^e$ 乗の非零定数倍になる。
$G(0)=1$ かつ $G(X)(X-1)=X^n-1$ だから、共通根は $-2$ のみで
$G'(-2)\ne0$。また $A'(-2)=0$ が法 $p$ で成り立つ。
$G(t)\equiv0\pmod{p^2}$ となる $t\equiv-2\pmod p$ を一次式で構成すると、
$A(t)\equiv A(-2)\pmod{p^2}$ である。

整数上で $G-G(t)=(X-t)Q$ と書く。終結式の写像との可換性と乗法性から

$$
 \operatorname{Res}(G,A)\equiv A(t)\operatorname{Res}(Q,A)\pmod{p^2}.
$$

$Q$ はモニックで、法 $p$ で $0,-2$ のどちらにも根を持たないため、
右辺の終結式は単元となる。この移し替えを `simple_contact` は
一般の整数係数多項式について証明する。

## 残る条件

$0$ は法 $p$ の平方なので、この同じ素数では従来の `Detects` は成立しない
（`Witness.not_detects`）。`symmetric_iff_remaining` により、奇平方全体の結論は
従来の `Residual` を満たし、さらに上の証人を一つも持たない根の判別式非平方性と同値。
この集合に入る根の有無や、従来の残余集合から実際に根が除かれることは未証明。
第2帯域に零点がない場合、全ての零点で $p^2\mid A(-2)$ となる場合、
$p\mid m$ の場合には別の議論が必要になる。

```sh
lake build Yamamura.Research.OddSquareTameZero
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/tame-imports.json
```

## 素数根の零点での有限検算

以下は **Lean の外の計算**。$n=q^2=2p+c$、$0\le c<p$ とし、
$H_c(x)=\sum_{j=1}^c x^j/j$ と書く。#801 の $e=1$ の式は整数評価でも
$$
 \Delta:=\frac{p F_n(-2)}{p}\equiv
 1+\frac{3^p-3}{p}+4H_c(-2)\pmod p .
$$
左辺は $p F_n(-2)$ を先に法 $p^2$ で計算してから $p$ で割る意味で使う。
実際 $w=(-2)^p$ とすれば $p F_n(-2)$ は法 $p^2$ で
$$
  p+w+w^2/2+p\big((1+w)H_{p-1}(-2)+w^2 H_c(-2)\big).
$$
$w\equiv-2\pmod p$、$w+w^2/2\equiv-(w+2)\pmod{p^2}$ と
二項展開から得る $pH_{p-1}(-2)\equiv1-w-3^p\pmod{p^2}$ を代入すればよい。
$\operatorname{lcm}(1,\ldots,n)/p$ は $p$ で単元なので、$\Delta\ne0$ は
`prime_root_obstruction` の $p^2\mid A(-2)$ を否定する。

| $q$ | $p$ | $c$ | $H_c(-2)\bmod p$ | $\Delta$ | 最小の従来の検出素数 |
|---:|---:|---:|---:|---:|---:|
| 5 | 11 | 3 | 1 | 5 | なし |
| 1286039 | 729130099363 | 195636110795 | 615806246382 | 486414971937 | 223 |
| 1287101 | 776299522939 | 104029938323 | 269755213415 | 63988954106 | 233 |
| 1288697 | 622969016771 | 414801924267 | 426580533621 | 614307055176 | 227 |

大きい3例では第3四分区間の素数根に対して $p=2kq+1$ の形で候補を探した。
[検算コード](../../Yamamura/Research/check_tame_digit.cpp) は表の4組について、
両方の素数性、帯域、零点、最初の検出素数（1000 以下）、調和和の合同を再計算する。
大きい3例は従来の検査でも検出され、$q=5$ は有限検証範囲内である。
残余根の発見や範囲の拡張は主張しない。

### 計算法

$L$ は $L^2\ge c$ の 2 冪とする。変数 $t$ に対する二つの多項式
$$
 D_h(t)=\prod_{j=1}^h(Lt+j),\qquad
 N_h(t)=\sum_{j=1}^h x^j\prod_{1\le i\le h,\ i\ne j}(Lt+i)
$$
の値を $t=0,\ldots,h$ で持つ。$f^+(t)=f(t+h/L)$ とし、
$$
 D_{2h}=D_hD_h^+,\qquad N_{2h}=N_hD_h^++x^hD_hN_h^+
$$
で $h=1$ から $L$ まで倍増する。足りない値は等間隔の Lagrange 補間で計算する。
評価点 $a+i$ での補間式を $\prod_{j=0}^h(a+i-j)$ で割ると
$(-1)^{h-j}f(j)/(j!(h-j)!)$ と $1/(a+i-j)$ の畳み込みになる。
分母の非零は一括逆元の計算時に検査する。
畳み込みは基数 $2^{128}$ の整数積で行う。$p<2^{48}$、短い列の長さは $2^{24}$ 未満なので
桁上がりは生じない。最後に $L$ 項ずつの値を結合し余りを直接足す。

法 1000003 で $0\le c\le65536$ のうち $c\le12$ または
$c\equiv0,-1\pmod{1024}$ の141点を逐次和と照合した。
各表の値では逆向きの残りの和も別に計算し、
$H_c(-2)+2H_{p-1-c}(-1/2)=H_{p-1}(-2)$ を上の二項展開と照合する。
この照合にも同じ補間ルーチンを用いている。

再現環境は x86-64 Linux、g++ 14.2.0、GMP 6.3.0。Lean のビルドには不要である。

```sh
g++ -std=c++17 -O3 -Wall -Wextra Yamamura/Research/check_tame_digit.cpp -lgmpxx -lgmp -o /tmp/tame-digit
/tmp/tame-digit
```
