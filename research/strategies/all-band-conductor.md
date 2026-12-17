# 任意の先頭桁での導手積と、47 の第4帯域

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) と
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の共通部分。
§§1–2 の主張は Lean で検証した。§3 は紙上の応用候補、§4 は独立の有限検算である。

## 1. 同じ次数で導手を選ぶ

$n$ を正整数、$p$ を素数とし、
$1\le b<p,\ e\ge1,\ bp^e\le n<(b+1)p^e$ とする。
$L=\operatorname{lcm}(1,\ldots,n),\ A_n=LF_n,\ a=L/p^e$ と書く。有限体上で
$$
 H_b=\sum_{i=1}^{b}X^i/i,\qquad G_d=\sum_{i=0}^{d-1}X^i,\qquad
 T_{p,b}(d)=\operatorname{Res}(G_d,H_b)
$$
とおく。$H_b$ の定数項は零である。

[AllBandConductor.lean](../../Yamamura/Research/AllBandConductor.lean) の
`Band.reduce` は $a$ が法 $p$ の単元で $A_n=(a H_b)^{p^e}$ となることを用いる。
実際、$p^e$ の倍数を指数とする項だけが残り、$i p^e$ の係数は $a/i$ になる。
`Band.resultant` は **任意のモニックな整数多項式** $f$ について
$$
 \operatorname{Res}(f,A_n)\equiv
 a^{\deg f}\operatorname{Res}(\bar f,H_b)\pmod p
$$
を示す。右引数の次数が落ちた分は左引数の最高次係数 1 で補われる。
次に終結式の乗法性と素体上の Frobenius を使う。

* `Band.subproduct` では $R_j=\operatorname{Res}(\Phi_j,A_n)$ として、$j>2$ の任意の有限集合で
  $\prod_j R_j$ が法 $p$ で平方になることと $\prod_j\operatorname{Res}(\bar\Phi_j,H_b)$ の平方性が同値になる。
  $p\mid j$ を許し、零を平方に含める。
* `Band.packet` は奇数 $d$ に対して $V_d=\prod_{j\mid d,\ j>1}R_j$ の平方性を $T_{p,b}(d)$ に移す。
  添字 $d$ を動かしても $A_n$ は変わらない。
  $n=m^2$、$m$ が奇数なら $V_n$ と判別式の比は非零有理数の平方である。
  従って $T_{p,b}(n)$ の非平方性が判別式の非平方性を与える（`Band.nonsquare`）。
* `remainder_test` は $U=bH_b$ をモニックにして
  $T_{p,b}(d)$ の平方判定を $\operatorname{Res}(U,G_d\bmod U)$ の平方判定に帰着する。
  より一般に `compressed` では任意の合同な多項式を使える。
  $\deg U=b$ なので余りを取った後の Sylvester 行列は高々 $2b-1$ 次である。
  $U$ の分解も無平方性も不要である。計算では $(X^k,G_k)$ を法 $U$ で保持し、
  $G_{2k}=(1+X^k)G_k,\ G_{2k+1}=G_{2k}+X^{2k}$ で更新できる。
* `test_lift` は $d>0$ と $t\ge0$ で
  $T_{p,b}(dp^t)=T_{p,b}(d) H_b(1)^{p^t-1}$ を示す。
  $G_{dp^t}=G_d^{p^t}(X-1)^{p^t-1}$ から従う。$p$ が奇素数で $H_b(1)\ne0$ なら
  非平方判定は根 $mp^u$ 全てに移り、$m\ge3$ で対称群まで従う（`Band.tower`）。
  $H_b(1)=0$ なら $t>0$ で右辺は零になり、同じ移送はできない。

`symmetric_iff_survives` により、奇平方全体の対称群の主張は
[元の残余条件](../README.md) を満たし、さらに **全ての** $p,b,e$ で上の $T_{p,b}(m^2)$ が平方になる根での
判別式非平方性と同値になる。この局所判定を全て通過する根の存在も不存在も示していない。
奇付値が生じる素数と、非平方単元を観測する素数は区別する。

第2帯域の単一導手 [#890](https://github.com/porarrirr/yamamura-conjecture/pull/890)、
第3帯域 [#947](https://github.com/porarrirr/yamamura-conjecture/pull/947)、
任意の帯域の議論 [#219](https://github.com/porarrirr/yamamura-conjecture/pull/219)・
[#323](https://github.com/porarrirr/yamamura-conjecture/pull/323) に関連する。
この形式化では個別の根の挙動を仮定せずに、元の整数の終結式から剰余環での計算までを接続した。

## 2. 第4帯域の完全な局所分類

[FourthBand47.lean](../../Yamamura/Research/FourthBand47.lean) は
$\mathbb F_{47}$ で $H_4=12X(X-5)(X-33)(X-39)$ を証明する。
奇数 $d$ では $12^{d-1}$ は非零平方で、$G_d(0)=1$ である。
従って $r=d\bmod46$ として平方性は
$$
 12(5^r-1)\cdot25(33^r-1)\cdot26(39^r-1)
$$
から読める。係数はそれぞれ $4,32,38$ の逆元である。`classify` は全ての奇数 $m$ で
$$
 T_{47,4}(m^2)\text{ が平方}
 \quad\Longleftrightarrow\quad m\bmod23\in\{0,1,7,10,13,16,22\}
$$
を示す。残る16剰余では、$4\cdot47^e\le m^2<5\cdot47^e$、$e\ge1$ なら、
全ての $u\ge0$ について次数 $(m47^u)^2$ の判別式は非平方、ガロア群は対称群になる。
7剰余についてはこの局所検査が平方になることだけが分かる。


## 3. 47 で一つの導手だけが負になる構成（紙上の候補）

第2帯域に検査する素数の上限を設けるとき、第4帯域が単独で別の情報を持つ例を作る。
ここで「正」「負」は有限体の非零平方・非平方を表し、整数の符号は表さない。

正整数の組 $(f_1,\dots,f_s)$ を固定し、まず $1\le f_1\le4$ とする。
任意に大きい $B\ge223$ に対し、相異なる奇素数 $q_i$ からなる根 $m=\prod q_i^{f_i}$ を以下のように選べる。

1. $n=m^2$ は厳密な二進第3四分位にある。各 $q_i$ は $B$ とともに無限大になる。
2. $p\le223,\ p\ne47$ では、全ての $R_j$（$j\mid n,\ j>1$）が法 $p$ で正になる。
   $p=2$ では法 2 の主張に限る。
3. $p=47$ では先頭桁が 4 で、**$R_{q_1^2}$ だけが負**、他は全て正になる。
   特に素数根での $R_{q_1}$ との相殺も、合成数根での混合導手との相殺も起きない。
4. $223<p\le B$ では先頭桁が全て 223 になる。従って $p\le B$ の範囲で
   先頭桁が 222 以下の全積の判定が負になる素数は 47 だけである。

これは小素数を避ける [#407](https://github.com/porarrirr/yamamura-conjecture/pull/407)・
[#936](https://github.com/porarrirr/yamamura-conjecture/pull/936) や、最小の検出素数を 19 に指定する
[#516](https://github.com/porarrirr/yamamura-conjecture/pull/516) と異なる指定である。
ここでは固定した 47 と一つの導手を指定し、根の素因数を全て動かす。
$B$ の増加速度は遅く、全ての第2帯域素数を抑える主張は含まない。

### 先頭桁を同時に選ぶ

$N=\lceil2000\log B\rceil$ とする。$p\le B$ の各素数で $\log 2/\log p$ の整数倍の小数部分を取り、
単位立方体を一辺 $1/N$ の小立方体に分割する。
$0,\dots,N^{\pi(B)}$ の二つの添字が同じ小立方体に入るから、差 $1\le k\le N^{\pi(B)}$ と整数 $v_p$ で
$$
 |k\log 2-v_p\log p|\le(\log p)/N\le1/2000
$$
が同時に成立する。$k\log 2\ge\log 2>1/2000$ だから $v_p\ge1$ である。
$p=3$ の座標と $\log 2/\log3$ の無理性から $B\to\infty$ で $k\to\infty$。

$223.25\cdot 2^k < n < 223.75\cdot 2^k$ とすれば
$223<n/p^{v_p}<224$。よって各 $p\le B$ の先頭桁は 223 の $p$ 進先頭桁 $b_p$ と等しい。
二進第3四分位の条件は $192<223.25<223.75<224$ から従う。
$k$ の上界から $\log\log m\ll B\log\log B/\log B$ である。

### 固定合同類と符号

$p\le223,\ p\ne47$ について、次の整数の最小公倍数を $M$ とする。

* $2$ と、各 $1\le j<b_p$ に対する $p^j-1$。
* $H_{b_p}(1)=0$ となる各 $p$ 自身。

有限計算は $M$ のビット長 513、$M\equiv7\bmod23$ を与える。重要なのは $23\nmid M$ である。
特に $p=23$ では $b_p=9$ で $H_9(1)\ne0$ である。
各 $q_i\equiv1\bmod M$ を課し、さらに $q_1\equiv3\bmod46$、
$i>1$ では $q_i\equiv1\bmod46$ を課す。いずれも固定法の既約な剰余類になる。
$S=\sum f_i$ とし、全ての $q_i$ を
$$
 ((223.25\cdot 2^k)^{1/(2S)},(223.75\cdot 2^k)^{1/(2S)})
$$
内で選べばよい。[固定法の算術級数の素数定理](https://kskedlaya.org/ant/chapter-5.html)
により各類の素数の個数は無限に増え、相異なるものを選べる。動く法に対する評価は使わない。

各 $d\mid n$ で $d\equiv1\bmod M$。$p\le223,\ p\ne47$ において $H_{b_p}$ の根 $x\ne0,1$ は
$H_{b_p}/X$ の根だから、その拡大次数 $j$ は $b_p-1$ 以下である。
$x^{p^j-1}=1$ より $x^d=x$、従って $G_d(x)=1$。
$x=0$ でも値は 1 で、$x=1$ が根なら $p\mid M$ より $G_d(1)=d=1$ である。
重根も重複度を込めて数えると $\operatorname{Res}(b_p H_{b_p},G_d)=1$。
§1 より各 $V_d$ は正で、$V_d=\prod_{1<j\mid d}R_j$ を順に解けば各 $R_j$ も正になる。

47 では $d\equiv3^{v_{q_1}(d)}\bmod46$ である。
§2 の積は $r=3^j\bmod46$、$0\le j\le8$ において最初の2項だけが正で、残りは負になる。
従って $V_d$ が負であることと $q_1^2\mid d$ が同値になる。
これは $R_{q_1^2}$ 一つだけを負にした符号列で実現され、約数を昇順に取ると解は一意である。

**高い冪への拡張。** 一つだけ負という結論を外せば、ある $f_i$ が 11 の倍数でないことだけでよい。
その添字を 1 とする。法 23 の非零平方群は位数 11 なので $u^{2f_1}\equiv9\bmod23$ を満たす
奇数 $u$ が取れる。$q_1\equiv u\bmod46$ に変えると $n\equiv9\bmod46$ となり、全積は負になる。
逆に全ての $f_i$ が 11 の倍数なら $23\nmid m$ のとき $n\equiv1\bmod46$、
$23\mid m$ のとき $m\equiv0\bmod23$ で、いずれも §2 の検出から外れる。


## 4. 有限検算

Python 3.12.16 の標準ライブラリで `python3 Yamamura/Research/check_all_band_conductor.py` を実行する。

* $2\le n\le51$、全素数 $p\le n$、$3\le d\le n$ が奇数で $d\mid n$ または $d\in\{3,5,7\}$ の全1,762組を検算した。
  一方は元の $A_n$ の乗算行列を $\mathbb F_p[X]/G_d$ 上で作り、他方は
  $(a/b)^{d-1}\operatorname{Res}(U,G_d\bmod U)$ を計算した。$p\mid d$ の190組、零の86組を含め全て一致した。
  別に $d=3$、奇素数の402組で一段の持ち上げも確認した。
* 法 46 の全23奇数剰余について §2 の分類を確認した。§3 の $M$ と $3^j$ の判定も再現できる。
* 次の根はどちらも二進第3四分位で $4\cdot47^8\le n<5\cdot47^8$ に入る。
  全素数 $p<47$ で $T_{p,b}(n)$ は正になる。表の値は $U=4H_4$ としたときの
  $\operatorname{Res}(U,G_d\bmod U)$ であり、元の整数終結式とは平方因子が異なる。

| 根 $m$ | $m\bmod46$ | $d=m$ での値 | $d=m^2$ での値 | 最小の第2帯域検出素数 |
| --- | --- | --- | --- | --- |
| $10\,614\,911$（素数） | 43 | 36 | 44 | 521 |
| $10\,491\,361=31\cdot338\,431$ | 3 | 1 | 44 | 521 |

この2例は **元の残余集合に属さない**。§3 の構成でも、$B$ を超える第2帯域素数や先頭桁 223 の検査は残る。
次の課題は、既に指定された残余根に対して、先頭桁と剰余の二条件を同時に満たす素数を確保すること、
または全ての検査が平方でも実際の整数積に奇付値が残ることを示すことである。
