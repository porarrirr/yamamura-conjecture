# 固定素数の二ノルムを、同じ 2 冪次体で比較する

[親 issue #1](https://github.com/porarrirr/yamamura-conjecture/issues/1) の探索段階の数学的研究。
$q$ を動かさない。[#805 の素元の積公式](https://github.com/porarrirr/yamamura-conjecture/blob/1bcf230427f27463f0dd3a8ba6f47e05c28eda00/research/strategies/odd-square-smith-reciprocity.md)
を二つの層に共通な体まで下ろし、共通素因数ごとに必要な相対位置を比較する。
以下は紙上の証明案。全素数に対する結論は未解決である。

## 1. 固定した $q$ に対する判定

$q$ を奇素数、$n=q^2$、$L=\operatorname{lcm}(1,\ldots,n)$、
$A=L(1+\sum_{j=1}^n Z^j/j)$ とする。$R=\operatorname{Res}(\Phi_q,A)$、
$S=\operatorname{Res}(\Phi_{q^2},A)$、$W=RS$。$R,S$ は正で
$$
 \operatorname{disc}(F_n)=\left(\frac{q}{L^{(n-1)/2}}\right)^2 W .
$$
非零性と対称群への接続には
[#796 の galois_iff_units](https://github.com/porarrirr/yamamura-conjecture/blob/4fafec407a57c49a87e9e27fb822d365e5db8242/Yamamura/Research/OddSquareReduction.lean)
を使う。$M$ を $n$ 以下最大の 2 冪とし、同稿で残る $3M/2<n<7M/4$ を扱う。
なお $q=2$ でも直接計算で $R=5,\ S=145$ なので平方自由部分は異なる。

$q-1=Nh$、$N$ は 2 冪、$h$ は奇数と書く。
$K_i=\mathbb Q(\zeta_{q^i})$、$\zeta_{q^2}^q=\zeta_q$、
$E\subset K_1$ は次数 $N$ の体、$\sigma$ はそのガロア群の生成元とする。
$$
 a=N_{K_1/E}A(\zeta_q),\qquad b=N_{K_2/E}A(\zeta_{q^2}),\qquad
 \pi=N_{K_1/E}(1-\zeta_q).
$$
$N_{E/\mathbb Q}a=R,\ N_{E/\mathbb Q}b=S$。
$x^\#=\prod_{i=1}^{N-1}\sigma^i x$ とし、$c(x)$ を $x$ の整数基底に関する係数の最大公約数とする。
使う整数は
$$
 c_a=c(a^\#),\qquad c_b=c(b^\#),\qquad
 \Delta=\gcd(c(a^\# b^\# b),c(a^\# b^\# a)).
$$

**定理 A.** $c_a=c_b=1$ なら
$$
 \boxed{\quad
 \gcd(R,S)<(4q^2+1)(12q^2+1)
 \ \Longrightarrow\ \operatorname{sf}(R)\ne\operatorname{sf}(S).\quad} \tag{1}
$$
このとき $\gcd(R,S)=\Delta$ なので $R,S$ 自体の計算も素因数分解も不要である。
$q\equiv3\bmod4$ なら右の比較量はさらに $(6q^2+1)(10q^2+1)$ に上げられる。
大きさで決まらない場合も、次のいずれかで同じ結論が出る。

* $\Delta$ が 1 または素数冪。
* §4 の相対位置別の整数 $D_j$ のうち、平方でないものが高々一つ。
* 平方でないものがちょうど二つ $D_i,D_j$ で、次の条件が破れる。
$$
 D_i\equiv D_j\equiv
 \begin{cases}
 3\bmod4 & i-j\equiv N/2\pmod N,\\
 1\bmod4 & \text{それ以外}.
 \end{cases} \tag{2}
$$

特に $q\equiv3\bmod4$ なら $N=2$ なので、等しい平方自由部分を持つためには
**二方向の整数が両方とも $3\bmod4$** でなければならない。
$c_a=c_b=1$ は二つのノルムが平方自由という仮定より弱く、単一の場所での任意の深さを許す。
§5 は内部に重なりがあっても使える別の判定である。

## 2. 異なる二層の素元が一致する

$\mathfrak p$ での単元の二次指標を平方なら 0、非平方なら 1 とするビット $\chi_{\mathfrak p}$ で書く。
$W$ は $2,q$ のいずれでも単元である。実際、$A$ の還元はどちらでも単項式である。
$i\in\mathbb Z/N$ として
$$
 X_p(i)=\sum_{\mathfrak p\mid p}v_{\mathfrak p}(a)\chi_{\mathfrak p}(\sigma^i\pi),\qquad
 Y_p(i)=\sum_{\mathfrak p\mid p}v_{\mathfrak p}(b)\chi_{\mathfrak p}(\sigma^i\pi)
 \quad(p\ne2,q)
$$
を $\mathbb F_2$ で定義する。全成分 1 の列を $\mathbf1$ とすると
$$
 \sum_p X_p=e_1\mathbf1,\qquad \sum_p Y_p=e_2\mathbf1,\qquad e_1+e_2=1. \tag{3}
$$

**証明.** まず $K_1,K_2$ で $A(\zeta_d)$ と $1-\zeta_d^u$ に
[二次 Hilbert 記号の積公式](https://www.jmilne.org/math/CourseNotes/CFT.pdf) を使う。
$d=q,q^2$、$u$ は $d$ と互いに素。
$q$ 上の寄与はどちらでも $L/q^2$ の法 $q$ の指標である。
2 上では #805 §1 の計算を記す。非分岐局所体の Frobenius を $F$、
$\lambda(v)=\overline{(v^2/F(v)-1)/2}$ とすると、二単元の Hilbert 記号のビットは
$\operatorname{Tr}(\lambda(v)\lambda(w))$。$z=\zeta_d$、
$\epsilon=(L/M-1)/2\bmod2$ として、法 4 で残る指数は $M/2,M,3M/2$ だけだから
$$
 \lambda(A(z))=\epsilon+z^M+z^{-M},\qquad
 \lambda(1-z^u)=z^u/(1+z^u).
$$
逆数対で後者の和が 1 になるので、全 2 進素点のトレース和は
$\epsilon\varphi(d)/2+\mu(d)\bmod2$。二層の差は 1、いずれも $u$ に依存しない。
従って $2,q$ 以外の奇素点の寄与も二層で反対の定数である。

ここで
$N_{K_2/K_1}(1-\zeta_{q^2})=1-\zeta_q$。
各層で $u$ を $\sigma^i$ の全持ち上げにわたり動かすと、個数は $h$ または $qh$ で奇数。
従ってビットを加えても元の定数が保たれ、素元側の積はどちらも $\sigma^i\pi$。
剰余体を次数 $f$ だけ拡大したとき基礎体の単元のビットは $f$ 倍になり、
これはノルムの付値に掛かる $f$ そのものである。よって (3) を得る。

両ビットは $q$ から直接決まり、
$
 e_2=\left[\left(\frac{L/q^2}{q}\right)=-1\right]
       +\epsilon\frac{q-1}{2}\pmod2,\qquad e_1=1-e_2 .
$

## 3. 内部に重なりがないときの相対位置

$p\ne2,q$ は $E$ で非分岐であり、
$$
 v_p(c_a)=v_p(R)-\max_{\mathfrak p\mid p}v_{\mathfrak p}(a).
$$
実際 $a^\#=R/a$ であり、整数の内容の付値はすべての場所の付値の最小値。
$b$ も同様で $\Delta=\gcd(S c_a,R c_b)$ である。
従って $c_a=1$ は、$R$ を割る各素数が $E$ で完全分解し、その上で
$a$ が正の付値を持つ場所が一つだけという条件に等しい。
$K_1,K_2$ 自体での完全分解は必要ない。

以下 $c_a=c_b=1$ とし、反対に $\operatorname{sf}(R)=\operatorname{sf}(S)=D$ と仮定する。
$p\nmid D$ は (3) に寄与しない。
$p\mid D$ では $a,b$ の唯一の場所を $\mathfrak a_p,\mathfrak b_p$ とし、
$\sigma^{j_p}\mathfrak b_p=\mathfrak a_p$ を満たす $j_p\bmod N$ を取る。
$T$ を列のシフト $(Tx)(i)=x(i+1)$ とすると $Y_p=T^{j_p}X_p$。
$$
 B_j=\sum_{p\mid D,\ j_p=j} X_p,\qquad
 \sum_j B_j=e_1\mathbf1,\qquad \sum_j T^j B_j=e_2\mathbf1 . \tag{4}
$$
従って一方向だけでは両定数が等しくなる。特に $D=1$ も不可能である。

**二方向の場合。** $i,j$ の二方向だけなら (4) から
$(1+T^{i-j})B_i=\mathbf1$。$s=\gcd(i-j,N)$ とすると $N/s$ は偶数、
$(N/(2s))(i-j)\equiv N/2\bmod N$ である。反復すれば
$$
 (1+T^{N/2})B_i=(N/(2s)\bmod2)\mathbf1.
$$
他方 $\sigma^{N/2}$ は複素共役。
$\bar\pi/\pi$ は $-1$ と奇数位数の根の積なので、各 $p$ で
$(1+T^{N/2})X_p=[p\equiv3\bmod4]\mathbf1$。
よって各方向にある $D$ の素因数の積は (2) の剰余を持つ。

**大きさ。** $p\mid S$ なら $f=\operatorname{ord}_q(p)$ に対し
$p^f\equiv1\bmod q^2$ である
（[既存の持ち上げの排除](https://github.com/porarrirr/yamamura-conjecture/blob/92d2487aa0143057103721261906a9cecda62b03/research/strategies/prime-square-teichmuller-parity-cut.md)）。
確認のため、もし位数が $qf$ に上がるなら、$p\le n$ では
$p^e\le n<p^{e+1}$ として還元に現れる非零根の次数が
$\lfloor n/p^e\rfloor-1<q$ で矛盾する。$p>n$ では上側の根 $z$ に対し
$y=z^q$ とすると $Z^q-y$ の全根で $F_n$ が消える。従って
$$
 \sum_{j=0}^{q-1}\frac{y^j}{qj+r}=0\qquad (1\le r<q).
$$
左辺を $r$ の有理関数と見て通分すると $\sum_j y^j=0$ より分子は高々 $q-2$ 次。
$r=0$ で分子は非零なので矛盾する。

$p\mid D$ なら $f$ は奇数で $f\mid v_p(R),v_p(S)$。
従って $p^f\mid\Delta$ で $p^f=1+2k_p q^2$、$k_p\ge1$。
異なる素数で $k_p$ は異なる。$q\ge5$ で $3\nmid W$ である。
実際、3 での正規化還元の非零根は先頭桁が 2 のときの 1 しかなく、1 は両導手の原始根ではない。
$q^2\equiv1\bmod3$ より $k_p\not\equiv1\bmod3$。三素数以上なら $(1+4q^2)^3$ だけで両下限を超える。
ちょうど二素数なら各方向に一つずつで (2) により $p^f$ 同士が法 4 で等しい。
したがって二つの $k_p$ はともに偶数なら小さい順に少なくとも $2,6$、
ともに奇数なら $3,5$。$N=2$ なら後者だけが可能。これで (1) と強化版を得る。

**固定した $q$ ごとに下限を引き上げる方法。** $k_p\le K$ を排除したいとき、
$p=2kq^2+1$（$1\le k\le K$）という素数と $p\le 2K+1$ の素数だけを調べればよい。
実際 $f>1$ なら $p-1$ は $2k_p q^2$ を割り、かつ $q\nmid p-1$ なので $p-1\mid 2k_p$。
従ってこの有限リストから、例えば $R\bmod p$ だけで候補を消せる。
小さいほうのリストでは $q^2>(2K+1)^{2K+1}$ なら $p^f\ge q^2+1$ は不可能である。
実際 $p<n$ で上側に接触するには $f\le p-2$ が必要である。
残った候補から同じ偶奇の最小の二つを使い、三素数以上の場合は別に最小三つの積と比較する。

## 4. 素因数分解を使わない計算

$c_a=c_b=1$ のとき
$$
 D_j=\Delta/c(a^\#\sigma^j b^\#).
$$
実際、共通の $p$ で二つの場所が一致すれば、$a\sigma^j b$ の最大付値は
$v_p(R)+v_p(S)$、異なれば $\max(v_p(R),v_p(S))$。
従って $D_j$ は $j_p=j$ の素数の $p^{\min(v_p(R),v_p(S))}$ の積。
各 $D_j$ は互いに素で積は $\Delta$。平方仮定の下では
$\operatorname{sf}(D_j)=\prod_{p\mid D,\ j_p=j} p$。
ここで平方性だけなら整数平方根で判定できる。

さらに (4) の列も Jacobi 記号で検査できる。$c_a=1$ なので
$\ell(a^\#)=1$ を満たす整数線形形式を取る。
$$
 u_i=\ell(a^\#\sigma^i\pi),\qquad
 (-1)^{B_j(i)}=\left(\frac{u_i}{D_j}\right) . \tag{5}
$$
$p\mid D_j$ で $a^\#$ は $\mathcal O_E/p$ のただ一つの成分で非零。
したがって $u_i\bmod p$ は $\sigma^i\pi\bmod\mathfrak a_p$ に等しい。
Jacobi 記号では奇付値の素数だけが残るので、平方仮定の下で (5) が従う。
すなわち全方向を使う場合でも (4) に失敗すれば非平方性が従う。

## 5. 内部の重なりも含む一か所または二か所の障害

今度は $c_a,c_b$ への仮定を外す。有限集合 $P=\{p:p\mid\Delta\}$ のみを使う。
$p\nmid\Delta$ なら $p$ が $W$ を割る場合でも層を合わせて正の付値の場所は一つで、
その剰余次数は 1。これは §3 の内容の公式から直ちに従う。
従って $W$ が平方なら $p\notin P$ の寄与はすべて零となる。
$P$ では $X_p,Y_p$ を実際の付値で計算する。そこで既に有理付値の偶奇が異なれば終了である。

列に対するシフト環を
$$
 \mathcal B=\mathbb F_2[T]/(T^N-1)=\mathbb F_2[t]/(t^N),\quad t=T+1
$$
とする。列 $x$ を $\sum_i x(i)T^{-i}$ に対応させるとシフトは $T$ 倍、
$\mathbf1=t^{N-1}$。任意の単元 $U$ は $U(1)=1$（$T$ 表示）を満たし、
$U\mathbf1=\mathbf1$。従って平方仮定の下で (3) から
$$
 \sum_{p\in P}(X_p+U Y_p)=t^{N-1}\quad\text{がすべての }U\in\mathcal B^\times
 \text{ で成り立つ}. \tag{6}
$$
ここで $U$ は単一の回転だけでなく、奇数個の回転の和も許す。

**定理 B.** $\nu$ を $t$ 進の消滅次数、$\nu(0)=N$ とする。
$W$ が平方なら次の少なくとも一つが必要である。

1. 一つの $p\in P$ で $\nu(X_p)\ne\nu(Y_p)$。
2. 異なる $p,l\in P$ で $d_j=\nu(X_j)=\nu(Y_j)<N$（$j=p,l$）であり、
   $$
   \frac{X_p/t^{d_p}}{Y_p/t^{d_p}}
   \not\equiv
   \frac{X_l/t^{d_l}}{Y_l/t^{d_l}}
   \pmod{t^{N-\max(d_p,d_l)}} . \tag{7}
   $$

証明は、$X_p+U Y_p=0$ の解を比較する。一方のみ零の場合を含め次数が異なれば解がない。
ともに零なら制約なし。同じ次数 $d_p<N$ なら解は上の商に法 $t^{N-d_p}$ で一致する単元全体。
すべての二つの制約が両立すれば、精度が最大のものの代表元が全部を満たし (6) に反する。
$P$ が空でも (6) は不可能である。
特にどちらの障害もなければ $P$ の外に奇付値素数がある。ここで最後の言明には
$P$ の寄与を**実際の列**で計算することを使う。実際、全制約の共通解を (3) に使えば、
$P$ の外の列の和が非零となり、そこで正の付値の場所は一つしかない。

**偶数剰余次数の扱い。** $p$ が $E$ で分解しきらず、剰余次数が $d>1$ のとき、
各場所での $\sigma^i\pi$ の二次指標は一律に
$$
 -\left(\frac{-1}{p}\right)^{d/2}.
$$
実際 $F=\operatorname{ord}_q(p)$ は $d$ の奇数倍で、$p^{F/2}$ は逆元を与える。
原始 $q$ 乗根 $z$ に対し $(1-z)^{p^{F/2}-1}=-1/z$。
これを $(p^{F/2}+1)/2$ 乗すると主張の符号になる。
$\pi$ への積の個数と剰余拡大次数は奇数なので符号は保たれる。
従って正符号なら両列は零、負ならそれぞれ
$(v_p(R)/d)\mathbf1,(v_p(S)/d)\mathbf1$ である。
後者の係数の偶奇が異なると定理 B の一か所の障害となる。
このとき有理付値は両方とも偶数であり、この障害自体を非平方証明には使えない。

**一つの素数だけである場合の補足。** $\Delta=p$ なら
$v_p(W)-\max_{\mathfrak p\mid p}\{v_{\mathfrak p}(a),v_{\mathfrak p}(b)\}=1$。
平方仮定の下で非分解なら $d=2$、深さは一か所で 1、かつ上の符号より
$p\equiv1\bmod4$ が必要。完全分解なら正の深さはちょうど二か所（層を区別）、両深さとも奇数。
上下に一か所ずつなら回転で一致するので不可能。
同じ層に二か所かつ $p\equiv3\bmod4$ なら二か所は必ず複素共役である。
実際二か所の差を $k$、一か所の指標列を $C$ とすれば
$(1+T^k)C=\mathbf1$ である。しかも $(1+T^{N/2})C=\mathbf1$ だから
§3 の反復により $\gcd(k,N)=N/2$。

**片方だけを見る無条件の下限。** $e_i=1$ となる唯一の $i\in\{1,2\}$ を取る。
$c_a,c_b$ に条件を置かず、
$
 \operatorname{sf}(R)=\operatorname{sf}(S)\quad\Longrightarrow\quad
 \Delta\ge 2q^i-1. \tag{8}
$
実際 (3) からその層の列が非零の $p$ が要る。$F_i=\operatorname{ord}_{q^i}(p)$、
$d$ を $E$ での剰余次数とすると、$F_i/d$ は奇数。
その層の $E$ での各深さは $F_i/d$ の倍数である。
$d>1$ なら、その層だけで $v_p(\Delta)$ は少なくとも
$(d-1)F_i/d\ge F_i/2$ である。ここで
$v_p(\Delta)=v_p(W)-\max_{\mathfrak p\mid p}\{v_{\mathfrak p}(a),v_{\mathfrak p}(b)\}$ を使う。
$p^{F_i/2}\equiv-1\bmod q^i$ で奇数だから $p^{F_i/2}\ge2q^i-1$。
$d=1$ なら、上側に接触があるときは §3 の持ち上げ排除より
$F_1=F_2$。正の各深さは $F_i$ の倍数であり、
非零列と平方仮定により正の深さは層を合わせて二つ以上必要。
従って $p^{F_i}\mid\Delta$ で $p^{F_i}\ge2q^i+1$。これで (8) を得る。

ここで $e_i=1$ は少なくとも一つの素イデアルに奇付値があるという情報であり、
その下の有理素数で付値が奇数になることを仮定していない。
ただしこの層だけで内容が 1（$i=1$ なら $c_a=1$、$i=2$ なら $c_b=1$）であれば、
その場所は剰余次数 1 で同じ層に他の場所はない。よってこの層の有理ノルムは単独で非平方となる。
もう一方の層での相殺を防ぐために (1) や (8) が必要になる。

## 6. 再現と残る問題

[整数検算](../../Yamamura/Research/check_fixed_prime_alignment.py) は
$\mathbb Z[Z]/(Z^{q^2}-1)$ で $1+q$ の作用による共役積を二分して作る。
指数が $q$ の倍数でない各剰余類では係数が一定で原始根での和が零なので、
$q$ の倍数の係数だけを残す。続いて $\mathbb Z[Z]/(Z^q-1)$ で共役積を取る。
$E$ の元の内容は $\mathbb Z[\zeta_q]$ で計算してよい。
実際 $x/r\in E$ が上の体で整なら $E$ でも整である。
よって最終係数を他の係数から引いて最大公約数を取ればよい。

| $q$ | $N$ | $c_a$ | $c_b$ | $\Delta$ | (8) に必要な下限 |
|---:|---:|---:|---:|---:|---:|
| 5 | 4 | 31 | 1 | 31 | 9 |
| 7 | 2 | 1 | 1 | 1 | 13 |
| 29 | 4 | 1 | 1 | 1 | 1681 |
| 41 | 8 | 1 | 1 | 1 | 3361 |
| 59 | 2 | 1 | 1 | 1 | 6961 |

後四行は (8) 単独でも判定できる。
最初の行では法 31 で下側の二根は $2,4$、有理付値は $v_{31}(R)=2,\ v_{31}(S)=0$。
従って両方の深さが 1。$u=1,2,3,4$ の順に
$(1-2^u)(1-4^u)$ の指標が $-,+,+,-$ であり、一定でない。
(3) により他の素数の寄与が必須で、$\Delta$ を割る他の素数はない。
従ってその外に奇付値がある。これは #805 の例を小さい体で再検算したもの。

さらに §3 の $1\le k_p\le1000$ の全候補を素数冪の試し割りと下側の終結式の法 $p$ 計算で調べた。
$q=5$ でのみ $(k,p,f)=(15,751,1)$ が残るが、
$R\equiv126\cdot751\bmod751^2,\ S\equiv136\bmod751$。
つまり $751$ そのものが、持ち上がるにもかかわらず下側だけで奇付値となる。
他の四行で候補がないことだけからは非平方性を結論していない。

[Lean モジュール](../../Yamamura/Research/FixedPrimeAlignment.lean) の
`simultaneous` と `at_most_two` は精度の異なる合同条件の共通解と §5 の一か所または二か所への帰着、
`parity_witness` は列の非零和から有理付値の不一致を取り出す部分を仮定付きで検証する。
数体・局所記号の計算、定理 A と指数下限、実例の整数計算は Lean 外である。

```sh
lake exe cache get
python3 -m unittest discover -s tests
uv run --no-project --with python-flint==0.9.0 python Yamamura/Research/check_fixed_prime_alignment.py --mode projection 5 7 29 41 59
uv run --no-project --with python-flint==0.9.0 python Yamamura/Research/check_fixed_prime_alignment.py --mode lower 5 7 29 41 59
lake env lean Yamamura/Research/FixedPrimeAlignment.lean
python3 scripts/verify.py --report .lake/fixed-align.json
```

Lean/Mathlib 4.36.0。8 テスト、4196 ジョブ、研究モジュールと固定目標の kernel replay、
import・公理監査が成功。研究モジュールは直接 5、推移的 2403 imports。
検証は 38.97 秒、最大常駐 2,613,903,360 bytes。
整数検算は Python 3.14.5、python-flint 0.9.0。
5 個の射影の初回一括計算は 30.31 秒、最大常駐 3,869,310,976 bytes。
下側候補の検査を加えた一括再試行はメモリの空きが少なくなったため途中で止めた。
計算を上記の二つに分け、下側の全 5 個を再検証した（1.28 秒、39,256,064 bytes）。
射影値は最初の完走時のもの。分割後は両検査を合わせた既定の 5, 7, 29 および射影単独の 7 を再確認した。

**何が残ったか。** (8) を満たす大きい $\Delta$ が存在し得る。
とくに内部の重なりがなくても、二つ以上の相対位置を持つ共通奇付値素数が (2)、(4) を満たす可能性は残る。
内部の重なりがあれば、偶数剰余次数で非零の定数列が一つ現れるだけでも定理 B の判定を妨げ得る。
どちらも実際の調和係数で全て排除したわけではない。
定理 B の一か所または二か所とは、平方を仮定した際の符号の不一致を支える場所であり、
一か所か二か所の検査だけで任意の $q$ が解けるという意味ではない。
