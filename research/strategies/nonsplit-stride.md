# 非完全分解の二層同時消滅には増大する素数冪の費用が必要

[課題 #870](https://github.com/porarrirr/yamamura-conjecture/issues/870)、
証明グラフの `odd-prime-witness` に対する探索。
[内部対除去 §4–5](fixed-prime-pair-removal.md) の共通因子 $D_j$ について、
剰余次数が 1 でない素数が入り得る範囲を狭める。$D_j$ の上界は仮定しない。

## 命題

$q\ge5$ は素数、$n=q^2$、$F_n=1+\sum_{i=1}^n X^i/i$、
$A=\operatorname{lcm}(1,\ldots,n)F_n$、
$R=\operatorname{Res}(\Phi_q,A)$、$S=\operatorname{Res}(\Phi_{q^2},A)$。
素数 $p\mid\gcd(R,S)$ で $f=\operatorname{ord}_q(p)>1$ が奇数なら、
$$
 K=\frac{p^f-1}{n}\in\mathbb Z_{>0},\qquad
 \boxed{\ B^B\le n^2\ \Longrightarrow\ K>B^2\quad (B\in\mathbb Z_{\ge1}).\ }
$$
特に $q\ge1\,284\,239$ では $B=19$ が使える。
固定した $B$ に限らず、例えば $B=\lfloor(4-\varepsilon)\log q/\log\log q\rfloor$
は固定した $0<\varepsilon<4$ と充分大きな $q$ で使える。
次数の第3二進四分位条件や $RS$ の平方性はこの命題に不要である。

## 二層の入力

$p=q$ では $A$ は法 $q$ で非零単項式なので対象外。$p=2$ も同様。
まず $\operatorname{ord}_{q^2}(p)=f$ である。
[持ち上げの排除](https://github.com/porarrirr/yamamura-conjecture/blob/e82119f638fae1cb9e0fe8608ca60b2533016806/research/strategies/prime-order-boundary-escape.md)
の議論を記す。位数が増えるなら $qf$ になる。

* $p<n$ とし、$p^a\le n<p^{a+1}$、$b=\lfloor n/p^a\rfloor$ とする。
  $b<p$ かつ $b<q$（$p>q$ なら $a=1$）。
  法 $p$ で $A$ は単元倍を除き $ZP_b(Z)$、ただし
  $Z=X^{p^a}$、$P_b(Z)=\sum_{i=1}^b Z^{i-1}/i$ である。
  原始 $q^2$ 乗根の消滅なら、その $p^a$ 乗は同じ位数で $P_b$ の根だから
  剰余次数は $b-1<q$ 以下となり、増加は不可能。
* $p>n$ で位数が増えるなら、上層の消滅点 $y$ は $x=y^q$ の体上で次数 $q$。
  $F_n$ を $X^q-x$ で割った余りの非定数係数
  $\sum_{i=0}^{q-1}x^i/(qi+r)$ は $1\le r<q$ で全て 0 となる。
  $r$ を変数として通分した分子は $\sum_i x^i=0$ より次数 $\le q-2$、
  $r=0$ で非零。従って $q-1$ 個の相異なる零点を持てない。

$p<n$ ではさらに $b\ge 2f+2$ である。
[#794 の二軌道の論法](https://github.com/porarrirr/yamamura-conjecture/blob/e42b9d9eee5c9332c19da3262b5fe6b0db573a30/research/strategies/disjoint-exterior-cross-cut.md)
により、$P_b$ は位数 $q$ と $q^2$ の交わらない二つの長さ $f$ の軌道を持つ。
$q\nmid p-1$ なので $q^2\mid(p^f-1)/(p-1)$、従って各軌道の元の積は 1。
$b-1=2f$ なら根を尽くし、その積は Vieta による $b\ne1\bmod p$ と矛盾。
したがって $p\ge 2f+3$。$p>n$ でも奇数 $f\mid q-1$ より $2f\le q-1$ なので同じ不等式が成り立つ。

## 増大する下限の証明

位数の一致から $K$ は正整数。$K\le B^2$ と仮定する。

1. $p^2<K$ なら $p<B$、$2f<p$、$n<p^f$ より $n^2<B^B$ で矛盾。
2. $K\le p^2$ の場合を考える。$p>n$ なら $f\ge3$ から $p^f-1>np^2$ なので $p<n$。
   $f$ が合成数なら $3\le d<f$ なる約数 $d$ があり、
   $p^d-1$ は $n$ と互いに素で $p^f-1$ を割るので $K$ を割る。これは $p^d-1>p^2$ に反する。
   よって $f$ は奇素数である。
   $C=(1+p+\cdots+p^{f-1})/n$ は正整数で $K=(p-1)C$。
   $C=1$ なら $a=f-1,\ b=1$ となり不可能である。
   $C$ の素因子 $r$ は $p$ と異なり、$p\equiv1\bmod r$ なら $r=f$、
   そうでなければ $\operatorname{ord}_r(p)=f$。従って $C\ge f$。

   $Kn=p^f-1$ と $K\le p^2$ から $n\ge p^{f-2}$。
   一方 $\Phi_f(p)<2p^{f-1}$ かつ $C\ge3$ なので $n<p^{f-1}$。
   よって $a=f-2$ が確定し、
   $$
   (2f+2)C\le bC\le \Phi_f(p)/p^{f-2}<p+2.
   $$
   整数性から $(2f+2)C\le p+1$。従って
   $$
   K\ge ((2f+2)f-2)f
   =16(f-1)^2+2(f-3)^3+4(f-3)^2+2.
   $$
   すると $4(f-1)<B$ かつ $p<K\le B^2$ なので
   $n^2<p^{2(f-1)}<B^B$。再び矛盾。□

## どの積を制限できるか

[内部対除去](fixed-prime-pair-removal.md) の記法で、$q-1=Nh$、$N$ は 2 冪、$h$ は奇数、
$E$ は $\mathbb Q(\zeta_q)$ の次数 $N$ の部分体とする。
$D_j$ に寄与する場所は $E$ で完全分解した $p$ の上に残るので $f$ は奇数。
また両層に元々あり、$p\mid R,S$。両円分体での剰余次数は上で証明したとおりともに $f$。
$E$ での剰余次数は 1 なので、各層の $E$ へのイデアルノルムの各深さは
上の各場所の深さを $f$ 倍して足したものである。共役 gcd、相対位置の移動、段ごとの
内部対除去（最小値を両方から引く）、最後の二層の最小値は全て $f$ の倍数性を保つ。
従って $p\mid D_j$ なら $p^f\mid D_j$ である。

ゆえに $D_j\le 1+B^2n$ の方向に現れる素数は $f=1$、
すなわち全て $p\equiv1\bmod q^2$ である。
$q\ge1\,284\,239$ なら $D_j\le361n+1$ でこの結論を得る。
同じことは $\gcd(R,S)$ の奇剰余次数部分にも成り立つが、
**平方自由核に替えてはならない**。制限したのは $p^f$ が負担する大きさであり、
$p$ 自身の大きさではない。$D_j$ の一様上界や完全分解した素数での一根ずつの相殺排除は得ていない。

[Lean](../../Yamamura/Research/NonsplitStride.lean) の `small_stride_cost`, `nonsplit_stride`, `residual_cutoff`
および `residual_field_size` が検査するのは整数不等式と $B=19$ の代入である。軌道、円分体、余因子から整数不等式の仮定を
得る議論は紙上の証明候補。再検査は `lake env lean Yamamura/Research/NonsplitStride.lean`。

## 残余範囲での有限検査による下限の強化

$Q_0=1\,284\,239$、$q\ge Q_0$ とする。
$K\le H=10^7$ の可能性を、$q$ の上限を置かずに排除できる。
以下は前節の必要条件を用いた整数計算で、Lean の数値補題とは区別する。

実際、$K>p^2$ なら $p<\sqrt H$、$K\le p^2$ なら
$K=(p-1)C$、$C\ge f\ge3$。
従って $p\le\max(\lfloor\sqrt H\rfloor,1+\lfloor H/3\rfloor)<Q_0^2$ で、常に $p<n$。
上の二軌道条件から $3\le f\le(p-3)/2$ は奇数。
$f$ の素数性にかかわらず $q\nmid p-1$ だから
$$
 T=\frac{p^f-1}{p-1},\qquad C=\frac{T}{q^2}=\frac K{p-1}\in\mathbb Z,\qquad
 1\le C\le\min\left(\left\lfloor\frac H{p-1}\right\rfloor,
 \left\lfloor\frac T{Q_0^2}\right\rfloor\right).
$$
この範囲の全ての候補を次の二通りに列挙する。

* $f$ が素数なら、$C=1$ は先頭桁 $b=1$ になるため不可能。
  前節の通り $C$ の各素因子は $f$ または法 $2f$ で 1 である。
  $f\mid T$ なら $p\equiv1\pmod f$ であり、
  $p=1+ft$ を等比和に代入すると $T\equiv f\pmod{f^2}$ となる。
  従って $C$ は $1+2fj$（$j\ge1$）または $f(1+2fj)$（$j\ge0$）。
* $f$ が合成数なら $3\le d<f$ なる約数を一つ選ぶ。
  $q\nmid p^d-1$ なので $p^d-1\mid K$、従って $p^3-1\le H$ で
  $C$ は $(p^d-1)/(p-1)$ の倍数。

$T$ を割り切る各 $C$ で $T/C$ が平方かどうかを整数平方根で検査する。
ここでは平方根の素数性も、第3二進四分位も、調和多項式の実際の消滅も要求していない。
従ってこの過大集合で平方が一つもなければ十分である。

Python 3.12.16（標準ライブラリ）の実行結果：

```text
$ python3 Yamamura/Research/check_nonsplit_stride.py 1000000
H, pairs, trials, divisors, squares: 1000000 131344 499630 28220 0
$ python3 Yamamura/Research/check_nonsplit_stride.py 10000000
H, pairs, trials, divisors, squares: 10000000 1331594 6473273 290333 0
```

出力は順に上限 $H$、粗い $C$ の範囲が空でない $(p,f)$ の数、
合同条件適用後の $C$ の試行数、$C\mid T$ の成立数、平方の個数。
従ってこの残余範囲では $D_j\le10^7q^2+1$ の方向はすべて完全分解である。

さらに、この範囲の $D_j$ は 1、または完全分解素数一つの一乗に限られる。
実際、可能な素因数は全て $2n+1$ 以上で、残余範囲では $(2n+1)^2>10^7n+1$。
したがって $D_j>1$ なら対を除いた後の二層の最小の深さは 1。
元の層での消滅点の個数や各点の深さはこの結論では決まらない。

## 上層だけの消滅と #882 の別の素数

残余下限以上では、二層の共通性を仮定せず同じ有限下限が成り立つ。
$q\ge1\,284\,239$、$n=q^2$、$p\mid S$、$f=\operatorname{ord}_{q^2}(p)>1$
が奇数なら $p^f>10^7 n+1$。

$p>n$ なら $p^f>n^3$ なので自明。$p<n$ なら上層での消滅だけで、
$P_b$ に次数 $f$ の因子がある。従って $f\le b-1\le p-2$。
$b<q$ は変わらないため位数の上昇は起こらず、$f=\operatorname{ord}_q(p)$。
有限検査の二軌道仮定を用いていた箇所は $f\le(p-3)/2$ だけである。
$p^2<K$ の $p$ 上界、$K\le p^2$ の $f$ 素数性と $C\ge f$、
$C=1$ が $b=1$ になる矛盾、その他の合同条件はどれも一軌道でも成立する。
よって同じ整数検査を $f\le p-2$ に緩めれば十分。

```text
$ python3 Yamamura/Research/check_nonsplit_stride.py 10000000 --single-upper
H, pairs, trials, divisors, squares: 10000000 1391918 7149051 296216 0
```

[#882](https://github.com/porarrirr/yamamura-conjecture/pull/882) が強制する
別の素数が奇数剰余次数で非完全分解なら、この下限を超える。
これは剰余体の大きさの下限であり、有理素数そのものの下限ではない。
完全分解する場合や、上限より大きい剰余体での相殺は排除していない。
上の一軌道への帰着と有限整数検査は、Lean で検証した箇所ではない。
