# 法 $q^2$ の部分群の短区間にある素数と、上層を割る小さい素数

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) と
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) のための紙上の証明候補。
[先行する個数評価の §§1–3](https://github.com/porarrirr/yamamura-conjecture/blob/2f315afb73873f83237e7e792b9e85cd86d7923a/research/strategies/large-conductor-support.md)
では素数根 $q$ の上層を割る $p\le q^2$ の個数を $q^{2/3+o(1)}$ と上から抑えた。
ここでは $q^{7/11+o(1)}$ に下げる。鍵は素数とフーリエ周波数の積を同じ法で数えることである。
素数根の平均を取らず、零点の仮定も用いない。

## 1. 命題

$A_n=\operatorname{lcm}(1,\ldots,n)(1+\sum_{j=1}^n X^j/j)$、
$R_d(n)=\operatorname{Res}(\Phi_d,A_n)$ とする。奇素数 $q$ と正整数 $C$ を固定して

$$
 \mathcal P=\{p\text{ 素数}: \exists n,d,\quad
  p\le n\le Cq^2,\quad q^2\mid d\mid n,\quad p\mid R_d(n)\}
$$

とおく。ここで $n,d$ は正整数である。$\tau$ は正の約数の個数とする。このとき

$$
 |\mathcal P|\le 1+\tau(q-1)\big(66C+8(Cq)^{7/11}\big). \tag{1}
$$

特に $C=1$ では $n=d=q^2$ に限られ、上の漸近評価を得る。一般に
$m=cq$ なら $C=c^2$ を取ると、同じ $q$ を使う $m'\le m$ で
$q\mid m'$ となる全ての根を一度に扱える。$c\le q$ では
$O(\tau(q-1)(c^2 q)^{7/11})$ となる。$q^2$ が導手に入らない下層はここに含めない。

## 2. 位数別の制約

$p=q$ は最初の $1$ に計上する。他の $p\in\mathcal P$ について $p^e\le n<p^{e+1}$、
$b=\lfloor n/p^e\rfloor$ とする。$e\ge1$ であり、法 $p$ で $A_n$ は
$(\sum_{j=1}^b X^j/j)^{p^e}$ の単元倍である。実際、分母に $p^e$ を含む項だけが残る。
$\Phi_d$ はモニックなので終結式が消えれば代数閉包で非零共通根 $x$ がある。
$\Phi_d(X)\mid\Phi_{q^2}(X^{d/q^2})$ であり、$p\ne q$ より
$x^{d/q^2}$ は原始 $q^2$ 乗根である。従って
$f=\operatorname{ord}_{q^2}(p)$ は $[\mathbb F_p(x):\mathbb F_p]$ を割る。
上の和を $X$ で割ると

$$
 f\le b-1 <\min(p,Cq^2/p),\qquad f^2<Cq^2. \tag{2}
$$

この議論では $p\mid d$ も許している。

$f\mid q(q-1)$ である。$f=qh$、$h\mid q-1$ の場合、法 $q$ では $p^h=1$ であり
$p<Cq/h$ である。$h<\sqrt C$ なので、この $h$ での個数は
$h(C/h+1)\le 2C$。以下 $f\mid q-1$ の場合を扱う。

## 3. 素数と周波数の積

$Q=q^2$ とし、$H=\{x\in(\mathbb Z/Q\mathbb Z)^\times:x^f=1\}$ とおく。
法 $q$ の $f$ 個の解は単純根で一意に持ち上がるから $|H|=f$ であり、法 $q$ への射影は単射である。
$P$ を $f<p\le CQ/f$ かつ $p\bmod Q\in H$ を満たす素数の任意の集合とし、$M=|P|$ とおく。

まず $M\le C+f$。実際、各剰余類の代表はこの区間に高々 $C/f+1$ 個ある。
$M<64 C$ ならこの位数は処理済みとする。以下 $M\ge64 C$、従って $f\ge63 C$ とする。
$M>0$ から $f^2<CQ$ である。
$P$ の二つの素数の積は $H$ に入り、素因数分解の一意性から各整数は多くても二つの順序対から来る。従って

$$
 M^2\le 2f(C^2Q/f^2+1),\qquad M^2 f\le 4C^2 q^2. \tag{3}
$$

次に $T=\lfloor f/(4C)\rfloor$ とおく。$f/(8C)\le T\le f/(4C)$。
任意の単元 $a$ に対し

$$
 M\,\#\{1\le r<T:r\bmod Q\in aH\}\le f. \tag{4}
$$

実際、各組 $(p,r)$ を $pr\bmod Q$ に送ると $aH$ に入り、$0<pr\le Q/4$ である。
同じ剰余なら整数として等しい。$pr=p'r'$ のとき $r'< f<p$ なので $p=p'$、
次いで $r=r'$ となる。この単射で得る $f/M$ がフーリエ和の繰り返し回数を抑える。

## 4. 四次モーメント

$e_D(t)=\exp(2\pi it/D)$、$S(r)=\sum_{x\in H} e_Q(rx)$ とおく。
$E_D(U)$ を $U^4$ のうち $x_1+x_2=x_3+x_4\pmod D$ を満たす組の数とする。
$H$ の法 $q$ への像を $U$ とすれば直交性と単射性から

$$
 \sum_{r\bmod Q}|S(r)|^4=Q E_Q(H)\le Q E_q(U)\le Q(f^4/q+qf). \tag{5}
$$

最後の不等式も直交性だけで従う。$S_0(t)=\sum_{u\in U} e_q(tu)$ は
$t\ne0$ なら $tU$ の $f$ 個の元で一定であり、
$\sum_{t\bmod q}|S_0(t)|^2=q f$。ゆえに $|S_0(t)|^2\le q$ が非零周波数で成り立つ。
四乗和を $q$ で割ると零周波数で $f^4/q$、残りで高々 $q f$ となる。

$S$ も各単元剰余類 $aH$ 上で一定である。$1\le r<T<q$ は全て単元なので、
(4) により各 $aH$ のうち使う割合は高々 $1/M$ である。同じことは (4) の単射を
$1\le r<T$ 全体に使って直接示せる。実際、$p\in P$ では $S(pr)=S(r)$ なので
$$
 M\sum_{1\le r<T}|S(r)|^4=\sum_{p\in P}\sum_{1\le r<T}|S(pr)|^4
 \le\sum_{t\bmod Q}|S(t)|^4.
$$
(5) を代入して

$$
 \sum_{1\le r<T}|S(r)|^4\le Q(f^4/q+qf)/M. \tag{6}
$$

## 5. 短区間への適用

非負の核
$$
 K(x)=\left|\frac1T\sum_{j=0}^{T-1}e_Q(jx)\right|^2
     =\sum_{|r|<T}\frac{T-|r|}{T^2} e_Q(rx)
$$
の係数は非負で和は $1$ である。$p\in P$ なら $0<Tp/Q\le 1/4$ だから、
$\sin z/z$ の $[0,\pi/4]$ での下限と $\sin z\le z$ から
$K(p)\ge 8/\pi^2>4/5$。各 $p$ は $Q$ より小さいので $H$ 上で重複しない。
ゆえに

$$
 \frac45 M\le\sum_{x\in H} K(x)
 \le \frac fT + \sum_{0<|r|<T}\frac{T-|r|}{T^2}|S(r)|.
$$

$f/T\le 8C\le M/8$。零以外の重みの和は高々 $1$ なので、重み付き Hölder の不等式と
$|S(-r)|=|S(r)|$、(6) により

$$
 (2M/3)^4\le\frac2T\sum_{1\le r<T}|S(r)|^4
 \le\frac{16 C Q}{fM}(f^4/q+q f).
$$

従って
$$
 M^5\le128 C(q^3+q f^3). \tag{7}
$$

$M^5\le256 Cq^3$ のときは
$M^{55}\le256^{11} C^{11} q^{33}\le8^{55} C^{35} q^{35}$ とする。
他方 $M^5\le256 C q f^3$ のときは (3) から
$$
 M^{11}\le256 Cq(M^2 f)^3\le 16384 C^7 q^7.
$$
二つのうち少なくとも一方が成立するため $M\le8(Cq)^{7/11}$ を得る。
$M<64 C$ の場合と §2 の各 $h$ の上限を加え、$q-1$ の約数に渡って足すと (1) が従う。

## 6. 判別式への射程

$C=1$ なら上層を割る次数以下の素数の対数和も高々 $q^{7/11+o(1)}$ である。
例えば上層の平方自由部分の対数に下限 $L$ を別途証明できれば、
次数を超える上層の奇付値素数には $L-q^{7/11+o(1)}$ 以上の対数和が残る。
[全導手積の恒等式](../../Yamamura/Research/TruncatedLogConductorProduct.lean) により判別式が平方なら
それらの素数は全て下層でも奇付値である。
ここで示したのは小さい素数の個数上限である。上層自体が平方となる場合や、
次数より上の共通奇付値が全て相殺する場合は未解決である。


## 7. 形式化の範囲

[UpperFrequency.lean](../../Yamamura/Research/UpperFrequency.lean) には次を収録する。

- `frequency_sum` は非負で $w(pr)=w(r)$ を満たす重みに対し、§4 の単射による和の比較を示す。
  $w(t)=|S(t)|^4$ を入れると (6) に用いた比較となる。
- `frequency_bound` はこの重みを定数 $1$ にして、(4) の積の剰余の個数を抑える。
- `exponent_bound` は (3) の後半と (7) を仮定し、
  $M^{11}\le8^{11}C^7q^7$ を自然数の不等式として示す。

終結式から (2) への帰着、部分群と指数和の性質、(3)、(5)、核による (7) の導出と
位数ごとの集計は紙上の議論である。
