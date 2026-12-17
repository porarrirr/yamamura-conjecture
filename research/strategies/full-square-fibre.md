# 最上位の終結式を割る素数の持ち上げ

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) と
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の形式化。
[FullSquareFibre.lean](../../Yamamura/Research/FullSquareFibre.lean) は
[旧 #623 の補間部分](https://github.com/porarrirr/yamamura-conjecture/blob/e3fcf5e9755794cce5474fd9339b4fb9de2bbb18/Yamamura/Research/AboveDegreeRelative.lean)
を再利用する。根の存在への移行では
[#986 の Sylvester 行列の次数の処理](https://github.com/porarrirr/yamamura-conjecture/blob/3a210c7a4fa6ecbfb98984cfcefbfcc0c409aafe/Yamamura/Research/HarmonicOrbitJets.lean)
を参考にした。既知の紙上の持ち上げ条件については
[#305](https://github.com/porarrirr/yamamura-conjecture/blob/92d2487aa0143057103721261906a9cecda62b03/research/strategies/prime-square-teichmuller-parity-cut.md)
と [#987 §5](https://github.com/porarrirr/yamamura-conjecture/blob/b95bcb794737e4b6d83d266db52aa3e3eadd2443/research/strategies/long-cauchy-rows.md)
を参照。ここでは実際の整数終結式から出発し、上層を除外できるときの対称群までを一つのモジュールで検査する。

## 結論

$n=m^2$、$L=\operatorname{lcm}(1,\ldots,n)$、$A=L(1+\sum_{i=1}^n X^i/i)$ とし、
$$
 R_d=\operatorname{Res}(\Phi_d,A),\qquad
 V=\prod_{1<d\mid n,\ d<n}R_d .
$$
$V$ の全ての因子で次数は $n$ に固定する。

1. $m>1$、$p\nmid m$ が $R_n$ を割る素数なら、$p^s=1+mk$ となるどの自然数 $s,k$ でも $\gcd(k,m)>1$。
   $m=q$ が素数なら法 $q$ で 1 になる全ての指数が法 $q^2$ でも 1 になる。
2. 奇数 $m\ge3$ で、$s>0$ が $\operatorname{rad}(m)\mid p^s-1$ を満たせば、
   少なくとも一つの素数 $r\mid m$ で $v_r(p^s-1)>v_r(m)$。
   ここで $s$ は全ての $r$ に共通とする。各 $r$ で別個に持ち上がるとはいえない。
3. $m=q^a$、$q$ が奇素数、$a\ge1$ なら、**全ての**素数 $p\mid R_n$ で
   $p^{q-1}\equiv1\pmod{q^{a+1}}$。$p=q$ はそもそも非自明な各因子を割らない。
4. 2 の持ち上げが全ての $r$ で失敗する $p\nmid m$ または 3 の合同が失敗する $p$ で、
   $v_p(|V|)$ が奇数なら $\operatorname{Gal}(F_n/\mathbb Q)\simeq S_n$。
   これはそれぞれ `symmetric_of_no_lift` と `symmetric_prime_power` である。

## なぜ全消滅が不可能か

$p\nmid m$ なら、法 $p$ の代数閉包で $A$ が原始 $m^2$ 乗根 $x$ において消える。
$k$ が $m$ と互いに素なら $w=(x^m)^k$ は原始 $m$ 乗根であり、
$p^s$ 乗写像は $x$ を $xw$ に送り $w$ を固定する。従って $xw^j$ の全てで $A$ が消える。

$y=x^m$ と置く。$A(xZ)$ を $Z^m=1$ として整理し、定数を最後の係数に移すと、
$1\le i<m$ の各行で
$$
   \sum_{j=0}^{m-1}\frac{L}{mj+i}y^j=0
$$
を得る。各商は整数として取ってから還元する。定数項を変更する操作は行わない。

* $p>n$ なら $L$ は単元。$\sum_j y^j/(T+mj)$ の分母を払った多項式は、
  $\sum_j y^j=0$ により次数が高々 $m-2$ で、$T=0$ で非零である。
  上記 $m-1$ 個の相異なる零点とは両立しない。
* $p\le n$ なら $t=p^e\le n<p^{e+1}$ とする。$p\le t$ と $n<pt$ より $m<t$。
  $t$ を含む行番号 $i$ は $m$ と $t$ が互いに素なので零でない。
  この行で $mj+i$ が $t$ の倍数となる $j$ は法 $t$ で一意だから、範囲内に一項しかない。
  ちょうどその項で係数が単元になり矛盾する。

2 では $t=m/\gcd(m,p^s-1)$ とする。全ての $r\mid m$ で持ち上げが失敗すれば、
奇素数に対する指数持ち上げ補題により
$v_r(p^{st}-1)=v_r(p^s-1)+v_r(t)=v_r(m)$。
従って $p^{st}=1+mk$ で $k$ は $m$ と互いに素となり 1 に矛盾する。

## 限界と再検査

$R_n$ の素因数であるための必要条件である。
指定された残余根で $V$ が平方である場合や、$V$ の奇付値が全て許容された素数にあり
$R_n$ と完全に一致する場合が残る。特に $m=q$ で $p\equiv1\pmod{q^2}$ の場合はこの条件を通る。
この議論に零点の仮定はない。固定目標と選定経路は変えていない。

```sh
lake build Yamamura.Research.FullSquareFibre
lake env leanchecker --verbose Yamamura.Research.FullSquareFibre
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/fibre.json
```
