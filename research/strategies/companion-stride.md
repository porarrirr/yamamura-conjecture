# 二つの上層実素点に対する剰余体の下限と上端の桁制限

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) の
`odd-prime-witness` に対する探索。
[#882](https://github.com/porarrirr/yamamura-conjecture/pull/882) の随伴素数は、全積の平方性と小さな全深さの重なりを仮定したとき、
同じ有理素数上の二つ以上の上層実素点で奇深さを持たなければならない。以下はその**必要条件**であり、
随伴素数の存在自体や全積の非平方性を主張するものではない。

## 命題

$q\ge5$ は素数、$n=q^2$、$F_n=1+\sum_{j=1}^n X^j/j$、
$A=\operatorname{lcm}(1,\dots,n)F_n$、$\zeta$ は原始 $n$ 乗根とする。
$p\nmid2q$ を素数とし、$f=\operatorname{ord}_{q}(p)>1$ は奇数とする。
次のいずれかを仮定する。

* 上層の実円分体 $\mathbb Q(\zeta+\zeta^{-1})$ で $p$ 上の異なる二素点において
  $A(\zeta)A(\zeta^{-1})$ が正の深さを持つ。特に奇深さの二素点でよい。
* [#881](https://github.com/porarrirr/yamamura-conjecture/pull/881) のように、
  導手 $q$ と $q^2$ の両方で $A$ の終結式を $p$ が割る。

このとき $K=(p^f-1)/n$ は正整数であり、
$$
 \boxed{\quad B^{2B}\le n^9\quad\Longrightarrow\quad K>B^2
 \qquad (B\in\mathbb Z_{\ge1}).\quad}
$$
例えば固定した $0<\epsilon<9$ と充分大きな $q$ では
$B=\lfloor(9-\epsilon)\log q/\log\log q\rfloor$ を取れる。
#881 の同様の係数は 4 だった。これは $p^f$ の制限であって、$p$ の下限 $1+B^2n$ ではない。
特に上層内部で二素点が打ち消す場合に、$p^f$ が層間の最大公約数を割るとは限らない。

## 二軌道の入力

[持ち上げの排除](https://github.com/porarrirr/yamamura-conjecture/blob/f239e201ab38603472185a3d2b4ffd7dc03d7593/research/strategies/nonsplit-stride.md)
は上層の消滅一つだけで $\operatorname{ord}_{q^2}(p)=f$ を与える。
奇数次数では反転は Frobenius 部分群に属さず、各上層実素点には互いに逆の二つの
原始 $q^2$ 乗根の軌道が対応する。実素点で積が消えるなら少なくとも一方の軌道で $A$ が消える。
異なる実素点で選んだ軌道は交わらない。従ってどちらの仮定からも長さ $f$ の二つの
交わらない消滅軌道を得る。各軌道の根の積は $q^2\mid(p^f-1)/(p-1)$ により 1 である。

$p<n$ なら $p^a\le n<p^{a+1}$、$b=\lfloor n/p^a\rfloor$ と置く。
法 $p$ で $A$ は単元倍を除き $ZP_b(Z)$、$Z=X^{p^a}$、
$P_b(Z)=\sum_{j=1}^b Z^{j-1}/j$ である。二軌道はこの変換でも保たれる。
$b-1=2f$ なら $P_b$ の根の積は 1 のはずだが、Vieta では $b\ne1\bmod p$。
従って $b\ge2f+2$、$p\ge2f+3$ である。
これは[#794](https://github.com/porarrirr/yamamura-conjecture/pull/794) の二軌道制限と同じ入力である。

## 指数の上端を分ける

$p<n$ とする。$n\mid T=(p^f-1)/(p-1)<2p^{f-1}$ と $b\ge2f+2$ から $a\le f-2$。
$f$ が合成数なら $3\le d<f$ なる約数があり、$q\nmid p^d-1$ だから
$n\mid (p^f-1)/(p^d-1)<2p^{f-d}$、よって $a\le f-4$。
別の一様な制限は $a\le\varphi(f)-1$ である。実際、$q$ における位数が $f$ なので
$p^f-1$ の約数分解で $q^2$ は $\Phi_f(p)$ を割る。原始 $f$ 乗根での積と二項展開より
$
 n\le\Phi_f(p)\le(p+1)^{\varphi(f)}
 \le p^{\varphi(f)}\sum_{j=0}^{\varphi(f)}(\varphi(f)/p)^j<2p^{\varphi(f)}
$
である。最後は $p\ge2f+3$ による。$b\ge2f+2$ と併せればよい。
従って $a=f-2,f-3$ の双方で $f$ は奇素数である。
この二つの場合、$C=T/n=\Phi_f(p)/n$ と書く。$K=(p-1)C$。
$C$ の素因数は $f$ または $1\bmod 2f$ である。実際、前者以外ではその素数を法とする
$p$ の位数が $f$。また $f\mid T$ なら $p\equiv1\bmod f$、
等比和を展開すると $T\equiv f\bmod f^2$ なので $f^2\nmid C$。

**$a=f-3$ の場合。** $a\ge1$ より $f\ge5$。$n<p^{f-2}$ から $C>p$。
$f\mid C$ なら $C\ge f(2f+1)>6f+1$。
そうでない場合は $C\equiv1\bmod 2f$ で $C>p\ge2f+3$ だから、$6f+1$ 未満の候補は $4f+1$ だけである。
ところが $f\equiv2\bmod3$ なら $4f+1$ は 3 の倍数であり、素因数の制限に反する。
$f\equiv1\bmod3$ なら、$p$ が法 3 で 0、1、$-1$ のいずれでも
$T\equiv1\bmod3$ だが、$(4f+1)q^2\equiv2\bmod3$。従って $C\ge6f+1$。

このため
$$
 (2f+2)(6f+1)\le (2f+2)C\le \frac{\Phi_f(p)}{p^{f-3}} < p^2+p+2.
$$
$P=p-1$ と書くと $P^2+3P+4>12 f^2+14f+2$。
$P\le4f$ なら $P^2>12 f^2$、$P>4f$ でも同じ結論。
従って $8P>27f$ であり、$4K=4PC>81f^2$。
また $n<p^{f-2}$ なら整数性により $p^f-np^2=p^2(p^{f-2}-n)\ge p^2>1$。従って $p^2<K$。
特に **$(p-1)^2\le12 f^2$ ならこの指数は不可能**である。

**$a=f-2$ の場合。** $C=1$ なら $a=f-1$ となるので $C\ge f$。
今度は $(2f+2)C\le \Phi_f(p)/p^{f-2}<p+2$ だから
$p\ge(2f+2)f-1$ かつ $K\ge ((2f+2)f-2)f>2f^3$。
$K\le(9(f-1))^2$ なら $f\le40$。
この場合の有限検算は下記の通り。$3\le f\le40$ の奇素数について、
$$
 2f+3\le p\le 1+\left\lfloor\frac{81(f-1)^2}{f}\right\rfloor,\qquad
 f\le C\le \min\left(\left\lfloor\frac{81(f-1)^2}{p-1}\right\rfloor,
 \left\lfloor\frac{p+1}{2f+2}\right\rfloor\right)
$$
の素数 $p$ と整数 $C$ を全て調べる。2,095 組中 $C\mid T$ が 60 組、
$T/C$ が平方のものはない。よって $K>(9(f-1))^2$。また $p<K$。

## 結論

上記以外でも $p^2<K$ かつ $81f^2<4K$ である。

* $p<n,\ a\le f-4$ なら $n<p^{f-3}$ より $K\ge p^3$。
  このとき $p\ge 2f+3\ge9$。
* $p>n$ なら $f\ge3$ より $p^f-1>np^2$、かつ $2f\le q-1$ より $2p>9f$。

$K\le B^2$ と仮定する。$a=f-2$ の場合は $p<K\le B^2$、$9(f-1)<B$、
$n<p^{f-1}$ だから $n^9<B^{2B}$。その他の場合は $p<B$、$9f<2B$、
$n<p^f$ からやはり $n^9<B^{2B}$。これで命題が従う。

## 検証と限界

[検算スクリプト](../../Yamamura/Research/check_companion_stride.py) の標準実行は
$a=f-2$ の有限検算に対応する。追加検算では $5\le p\le251$ の全素数、
$8\le b<p$ の全てについて、実際の $P_b$ の既約分解と再合成を行った。
奇数次数 $f\ge3$ のモニック既約因子で根のノルムが 1 である条件は定数項が $-1$。
各 $P_b$ についてこのような**同じ次数の異なる二因子**を持つものはなかった。
従ってこの範囲の有理素数は、$q$ に上限を置かず、次数未満の二軌道の候補から外せる。
この追加検算は増大する下限の証明に不要である。

```text
python3 Yamamura/Research/check_companion_stride.py
uv run --no-project --with python-flint==0.9.0 python Yamamura/Research/check_companion_stride.py --harmonic
short exponent: triples, divisors, squares: 2095 60 0
harmonic: primes, bands, norm-one factors, same-degree pairs: 52 5664 44 0
lake env lean Yamamura/Research/CompanionStride.lean
```

Python 3.12.16、python-flint 0.9.0。
[Lean](../../Yamamura/Research/CompanionStride.lean) は上端二指数の整数不等式、
三次下限の移行、最後の $B$ の比較を検証する。有限検算は Python、円分体と軌道からの
帰着や余因子の合同式は紙上の証明である。
$p<n$ で $a\le f-4$ の任意の大きな $p$ における二軌道の排除や、上端二指数の残る範囲、
完全分解素数での相殺の排除は未解決である。

