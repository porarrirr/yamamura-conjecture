# 奇素数冪次数での臨界値の差と、親ごとの値の広がり

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) と
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の素数冪部分に対する紙上証明候補。
[三添字テンソルの限界](../failures/contact-shear.md) を調べるため、同じ親の子同士の差が生成するイデアルを決定する。
[従来の三次差商の下界](https://github.com/porarrirr/yamamura-conjecture/blob/8b6dad75cb5dad3b4d1fbe0216a1065227f563cc/research/strategies/cubic-critical-value-index.md)
との違いは、次数が奇素数冪なら同一導手内も含めて分岐付値を等式で求められる点である。
以下の分岐計算は未形式化。

## 臨界値の距離

奇素数 $q$、$n=q^b$、$b\ge1$、$L=\operatorname{lcm}(1,\ldots,n)$、
$A(X)=L(1+\sum_{k=1}^n X^k/k)$ とする。
異なる二つの $n$ 乗根 $y,z$ について、二つの位数の最大値を $q^s$、
$y/z$ の位数を $q^r$ と書く。$1\le r\le s\le b$。
$v(q)=1$ と正規化したとき
$$
 v(A(y)-A(z))=2(b-r)+1+\frac1{q-1}
 +\begin{cases}0&s=r,\\1-q^{-(s-r)}&s>r.\end{cases}                 \tag{1}
$$
恒等根を含んでもよい。定数項は差で消える。

### 補題

$B=b-r$, $N=q^B$, $x=y^{q^r}=z^{q^r}$ とし、$D_k=\sum_{j=0}^{N-1}j^k x^j$
（$k=0$ では重み 1）とする。

* $x=1$ なら $D_0=N$、$v(D_k)\ge B-v_q((k+1)!)\ge B-k/2$。
  実際 $(j+1)^{k+1}-j^{k+1}$ を合計すると、$(k+1)D_k$ が
  $N^{k+1}$ と下位の整数係数結合の差になる。帰納法と Legendre の公式を使う。
* $x\ne1$ なら $\delta=v(1-x)=1/\varphi(q^{s-r})$ とおく。
  $D_0=0$, $D_1=-N/(1-x)$, $v(D_k)\ge B-k\delta$ ($k\ge1$)。
  実際 $(1-x)D_k=\sum_{j=1}^{N}(j^k-(j-1)^k)x^j-N^k$。
  右辺で正次数 $i<k$ の和は $D_i+N^i$、定数の和は零。これで帰納法が通る。

### 証明

$q^r$ の倍数の項は消える。残りを $k=a+q^r j$、$1\le a<q^r$ にまとめ、
$a=q^t u$、$q\nmid u$、$h=r-t$ とする。各項群の差への寄与は
$$
 Lq^{-t}(y^a-z^a)\sum_{k\ge0}(-q^h)^k u^{-k-1}D_k.               \tag{2}
$$
これは有限個の分母の収束する幾何級数展開である。
$v(y^a-z^a)=1/\varphi(q^h)$。$v(L)=b$。

$x=1$ では級数の主項は $N/u$、残りの付値は $B+1/2$ 以上。
$h=1$ の主項の合計は $Lq^{1-r}N\sum_{u=1}^{q-1}(Y^u-Z^u)/u$、
ただし $Y=y^{q^{r-1}}, Z=z^{q^{r-1}}$。
和を $Y-Z$ で割れば剰余体で $q-1\ne0$ となる。
$h\ge2$ は $b-t+B\ge2B+2$ なのでこれを相殺しない。

$x\ne1$ では主項は $q^h N/(u^2(1-x))$。残りの付値は主項より
$h-\delta\ge1/2$ 以上高い。$h=1$ の主項の合計で、$Y-Z$ をくくった後の和は
$$
 W=\sum_{u=1}^{q-1}\frac{Y^u-Z^u}{u^2(Y-Z)} .
$$
$Y,Z$ は位数 $q^{s-r+1}$ の根で比は位数 $q$。
$\eta=v(Y-1)=\delta/q<1/2$ とすると $v(Y-Z)=1/(q-1)>\eta$。
従って付値が $\eta$ より大きい項を除き
$$
 W\equiv \sum_{u=1}^{q-1}1/u+(Y-1)\sum_{u=1}^{q-1}(u-1)/u.
$$
最初の和は法 $q$ で零、次の係数は $-1$ なので $v(W)=\eta$。
よって合計の付値は $2B+2-\delta+1/(q-1)+\eta$。
$h\ge2$ の各寄与は少なくとも $2B+4-\delta$。
$\delta-\eta=q^{-(s-r)}$ より (1) を得る。

## 全導手積への制約

$1\le i<j\le b$ とし、導手 $q^i,q^j$ の原始根間の全ての差 $A(y)-A(z)$ の積を
$D_{ij}$ とする。これはガロア不変な非零代数的整数なので非零整数である。
$r=s=j$ より
$$
 v_q(D_{ij})=\varphi(q^i)\varphi(q^j)(2(b-j)+1+1/(q-1)).
$$
特に $b=2$ では $q^2(q-1)$。従来の下界からの増分は一対あたり $b-j$ で、
最上層との対では下界の鋭さを確認する。$q$ は実際のどの層の終結式も割らない。
法 $q$ では $A$ の最高次項だけが残るためである。

従って全導手を二群に分けたとき、積の平方性を仮定すれば、一群の終結式積の平方自由部分は
群をまたぐ全ての $|D_{ij}|/q^{v_q(D_{ij})}$ の積を割る。
実際、各奇付値素数は反対側にも現れ、同一の上の素点で両群の積を還元すれば各群に零が一つ以上ある。
この必要条件は [#270](https://github.com/porarrirr/yamamura-conjecture/pull/270) の分岐因子を明示したもの。
非分岐部分の非整除は未証明である。

## 同じ親の子の差

$n=m^2$, $m=q^a$ とし、原始 $m$ 乗根 $x$ の全ての子 $y^m=x$ を取る。
$K=\mathbb Q(\zeta_n)$ の整数環で差 $A(y)-A(z)$ 全体が生成するイデアルは
$$
 (1-\zeta_n)^{\varphi(n)(2a+2+1/(q-1)-q^{-a})}\mathcal O_K .
$$
実際、分岐点では (1) で $b=s=2a$、$1\le r\le a$。
最小値は $r=a$ で達成される。

$p\ne q$ では子の還元は全て異なる。$p\le n$ では最大の $p$ 冪 $P\le n$ を取り、
$A$ は法 $p$ で非零定数倍の $\sum_{j=1}^{\lfloor n/P\rfloor}X^{Pj}/j$。
$\lfloor n/P\rfloor<p$ かつ $P\ge p$ なので項数は $m$ 未満。
$y\mapsto y^P$ は単射であり、この次数の多項式は全ての子で同じ値になれない。

$p>n$ では [#811 の零和補間](https://github.com/porarrirr/yamamura-conjecture/blob/337464a93528fe25e5d1c6c6e64d5fcad36f18dd/research/strategies/relative-frobenius-vanishing-sum.md)
を使う。子で一定なら $X^m-x$ を法とした剰余の非定数係数は全て零。
従って $\sum_{j=0}^{m-1}x^j/(Z+mj)$ は $Z=1,\ldots,m-1$ で零。
分子は $\sum x^j=0$ より次数 $m-2$ 以下で、極における評価により非零。矛盾する。
この非分岐部分の議論は $m$ が一般の奇数でも $p\nmid m$ で成立する。

## 検算

Python 3.14.5 で `python3 Yamamura/Research/check_contact_spread.py`。
$(q,b_{\max})=(3,6),(5,4),(7,3),(11,2),(13,2)$ の各 $1\le b\le b_{\max}$、
全 $1\le s\le b$ について原始 $q^s$ 乗根 $y$ と $z=y^h$ ($0\le h<q^s$, $h\ne1$) を検査。
入れ替えとガロア作用で全組を覆う。計 3,356 組で (1) と一致した。
検算は差を円分多項式で割り、$y-1$ の基底に移して最小付値を取る。
基底の各項の付値は整数を法として異なるので最小項の相殺はない。
