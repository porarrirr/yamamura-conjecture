# 第一帯域の全素数冪と二次指標

次数を $n=d t^2\equiv1\pmod4$ とし、$d$ を平方因子のない正整数とする。以下のガロア群の判定は $F_n=1+\sum_{k=1}^n X^k/k$ に適用する。#872 の $\psi$ は有理数体の Chebyshev 関数、$\psi_d$ は $\sum_{k\le x}(1+\chi_d(k))\Lambda(k)$ である。$d>1$ の場合に $\chi_d(k)=(k/d)$ は実二次体の指標になる。[定義](../../Yamamura/Research/EffectiveGrhNonsquare.lean)

## 平方因子の消去

$L=\operatorname{lcm}(1,\ldots,n)$、$R=\prod_{b\mid n,\,b>1}\operatorname{Res}(\Phi_b,LF_n)$ とする。判別式が有理数の平方なら既存の終結式公式から
$$
 dR=\left(\frac{L^{(n-1)/2}\sqrt{\operatorname{disc}(F_n)}}{t}\right)^2
$$
が整数の平方になる。平方因子 $t^2$ はこの整数等式を得る段階で消える。$p^e\le n<2p^e$、$e\ge1$ なら $LF_n\bmod p=cX^{p^e}$、$c=L/p^e\not\equiv0\bmod p$。したがって $R\equiv c^{n-1}\not\equiv0\bmod p$。$p\mid d$ なら $dR$ の $p$-進付値がちょうど1になり、矛盾する。さらに $p\nmid d$ なら $d$ は法 $p$ で平方になる。

ゆえに平方判別式では、第一帯域に冪を持つ**全ての奇素数** $p$ について $\chi_d(p)=+1$ が必要になる。この判定は $p\mid t$ でも成立する。第一帯域の局所平方類の紙上の議論は #19、平方因子を割る場合も使った実験は #159。本稿の Lean 宣言は `cofactor_square_mod` と `split_base` である。[#19](https://github.com/porarrirr/yamamura-conjecture/pull/19)・[#159](https://github.com/porarrirr/yamamura-conjecture/pull/159)・[形式証明](../../Yamamura/Research/FirstBandCharacter.lean)

## $\psi$ の差分に残る一項

$E=\lfloor\log_2 n\rfloor$、$\eta=+1$（$d\equiv1\bmod8$）または $-1$（$d\equiv5\bmod8$）と置く。平方判別式では任意の実重み $w(k)$ に対して
$$
 \sum_{n/2<k\le n}w(k)(1-\chi_d(k))\Lambda(k)
   =w(2^E)(1-\eta^E)\log 2 .
$$
奇素数の冪における係数は全て零、素数冪以外では $\Lambda(k)=0$。この半開区間に入る2の冪は $2^E$ だけである。特に $n\ge12$ で
$$
2\bigl(\psi(n)-\psi(n/2)\bigr)-\bigl(\psi_d(n)-\psi_d(n/2)\bigr)
  \ne (1-\eta^E)\log2
$$
が確認できれば $\operatorname{Gal}(F_n/\mathbb Q)\simeq S_n$。右辺は $0$ または $2\log2$。#909 の上界は帯域中の素数に関する条件を出発点にする。本稿は実際の判別式に関する平方仮定から全ての素数冪を同時に扱う。Lean 宣言は `weighted_defect`、`psi_interval`、`symmetric_of_psi_ne`。[#909](https://github.com/porarrirr/yamamura-conjecture/pull/909)・[形式証明](../../Yamamura/Research/FirstBandCharacter.lean)

## 偶数指数の回収

$\chi_d(p)=-1$ でも偶数指数 $e$ では $\chi_d(p^e)=1$。このため、上の差分を一度だけ見ても個々の非分解素数を検出できない場合がある。各 $h=2^j$ について $l_h=\lfloor(n/2)^{1/h}\rfloor$、$u_h=\lfloor n^{1/h}\rfloor$ とし、
$$
 B_h=2\bigl(\psi(u_h)-\psi(l_h)\bigr)-\bigl(\psi_d(u_h)-\psi_d(l_h)\bigr),
 \qquad
 C_h=\begin{cases}(1-\eta^{E/h})\log2 & h\mid E,\\0 & h\nmid E.\end{cases}
$$
$B_h-C_h$ は $(l_h,u_h]$ にある奇数 $k$ に関する $(1-\chi_d(k))\Lambda(k)$ の和であり、非負である。奇素数を底とする第一帯域の全ての冪が分解素数に由来することは
$$
   B_{2^j}=C_{2^j}\qquad
   \left(0\le j\le\lfloor\log_2 E\rfloor\right)
$$
と同値。実際 $n/2<p^e\le n$ に対し $e=2^j r$、$r$ を奇数とすると $p^r\in(l_{2^j},u_{2^j}]$ である。分岐素数なら指標は零、惰性素数なら指標は $-1$ なので、その項が厳密に正になる。逆にゼロでない項はその底の素数を与える。$e\le E$ により全ての指数を上記の有限範囲で回収できる。Lean 宣言は `rooted_psi`、`split_iff_psi`、`symmetric_of_root_interval`。[形式証明](../../Yamamura/Research/FirstBandRootIntervals.lean)

## 適用例と未解決点

* $p\equiv3\bmod8$ が素数なら $n=(p+2)p^{2a}$ の判別式は全 $a\ge0$ で非平方である。$p^{2a+1}\le n<2p^{2a+1}$、平方因子 $p^{2a}$ を消去した剰余は $2\bmod p$。これは非平方である。$a\ge1$ では $n\ge45$ なので、既存の交代群包含定理との接続で $S_n$ まで示す。正の指数での最小例は $n=45$、底 $p=3$。[形式証明](../../Yamamura/Research/FirstBandCharacter.lean)
* $n=153=17\cdot3^2$ では $3^4=81$ における指標は $+1$。$h=4$ の区間は $(2,3]$ で、$\chi_{17}(3)=-1$。$E=7$ なので $C_4=0$、$B_4=2\log3$。この特定の底に対する偶数指数の効果を `fourth_root_153` が示す。[形式証明](../../Yamamura/Research/FirstBandRootIntervals.lean)
* #872 をこの方法で解決するには、残る各非平方次数で少なくとも一つの $B_{2^j}>C_{2^j}$ を保証するか、等式を満たす次数を別の手段で処理する必要がある。今回の恒等式はこの存在を含意しない。$d=1$ の奇平方ではすべての指標が自動的に $+1$ になる。[統合課題](https://github.com/porarrirr/yamamura-conjecture/issues/872)
