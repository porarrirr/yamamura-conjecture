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
が検査するのは整数不等式と $B=19$ の代入である。軌道、円分体、余因子から整数不等式の仮定を
得る議論は紙上の証明候補。再検査は `lake env lean Yamamura/Research/NonsplitStride.lean`。
