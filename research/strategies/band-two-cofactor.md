# 第2帯域：次数を 1 ずらした余因子からの証人

対象：[親 #1](https://github.com/porarrirr/yamamura-conjecture/issues/1)、
[素数根 #870](https://github.com/porarrirr/yamamura-conjecture/issues/870)、
[合成数根 #871](https://github.com/porarrirr/yamamura-conjecture/issues/871)。
既存の `odd-residual-iff` の前提を満たし得ない根の十分条件である。
全導手積に奇付値を与える主張ではなく、`odd-prime-witness` と
`odd-composite-witness` はいずれも未解決のまま。

## 算術部分

[BandTwoCofactor.lean](../../Yamamura/Research/BandTwoCofactor.lean) の
`Yamamura.Research.OddSquare.Cofactor` 名前空間を使う。
$n=m^2$ とし、素数 $p\ge5$、$e\ge1$、
$2p^e\le n<3p^e$ を仮定する。指数 $e$ に上限はない。

* `exponent_reduce`：$A>0,\ A\mid n-1,\ D\mid n-1,\ (A,D)=1$、
  $D\equiv1\bmod r$、$z=2^{AD}\in\mathbf Z/p,\ z^r=1$ なら
  $2^n=2z^{((n-1)/A)\bmod r}$。実際 $n-1=ADj$ と書け、
  $Dj\equiv j\bmod r$ である。`detects` はこの置換後の
  $3(2^n+1)$ の非平方性から元の `Detects m p` を得る。
* `detects_from_index`：$m,D$ は奇数、$\ell>0$、
  $p-1=\ell^u(2D)\ell,\ 2D\equiv1\bmod\ell$、
  $\ell^u\mid n-1,\ D\mid n-1$ とする。$z=2^{(p-1)/\ell}\bmod p$、
  $s=((n-1)/\ell^u)\bmod\ell$ とすると、
  $[3(2z^s+1)]^{\lfloor p/2\rfloor}=-1\bmod p$ なら検出する。
  上の $D$ の役割をここでは $2D$ が担う。$\ell$ の素数性は不要。
* `detects_from_quartic`：$p\equiv2\bmod3,\ p-1=4\cdot2^tD$、
  $D$ は奇数、$2^t\parallel n-1,\ D\mid n-1$、
  $2^{(p-1)/4}=-1\bmod p$ なら検出する。このとき $2^n=-2$
  なので種は $-3$。平方根があれば非自明な 3 乗根ができるが、
  $p\equiv2\bmod3$ に反する。

## 実例

[BandTwoCofactorExamples.lean](../../Yamamura/Research/BandTwoCofactorExamples.lean)
の `certified4`, `certified3`, `certified5`, `certified7`, `certified11` が
それぞれ $m\ge1\,284\,239$、奇性、`ThirdQuarter m`、
`Detects m p` を証明する。$b=\lfloor\log_2(m^2)\rfloor$。

| 根 | $b$ | $p$ | $e$ | $t$ または $u$ | $D$ |
|---|---:|---:|---:|---:|---:|
| `root4` | 3560 | 449 | 404 | 4 | 7 |
| `root3` | 1757 | 199 | 230 | 1 | 11 |
| `root5` | 1538 | 31151 | 103 | 1 | 623 |
| `root7` | 1601 | 104231 | 96 | 0 | 7445 |
| `root11` | 1627 | 59068571 | 63 | 1 | 244085 |

`Certified.tower` は既存の `Detects.tower` を使い、
任意の $a\ge0$ で次数 $(mp^a)^2$ の判別式非平方性と対称群を与える。
$t,u$ や $e$ を固定しない一方、ここでの検査は五つの個別の根についてである。
根自体の素数性はこの結論に不要であり、`Certified` に含めていない。

## 再現と残る課題

```sh
lake build Yamamura.Research.BandTwoCofactorExamples
lake env leanchecker --verbose Yamamura.Research.BandTwoCofactor
lake env leanchecker --verbose Yamamura.Research.BandTwoCofactorExamples
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/selector-report.json
```

いずれかの証人の存在を各指定根で一様に導くことが未解決である。
この算術部分は素数分布・位相和・篩の評価を含まず、固定の有限個の指数や
合同類だけで全ての根を覆うとの主張もしていない。条件を満たす証人がない場合は、
別の第2帯域の証人、あるいは残余根に直接適用できる別の非平方性証明が要る。

## 補足：同じ証人による第3四分位への回帰

[BandTwoReturns.lean](../../Yamamura/Research/BandTwoReturns.lean) の
`Certified.returns_of_margin` は次を証明する。上の
`Certified m p` と、正の整数 $C$ および非負整数 $b$ に対し
$$
 6\cdot2^b(C+1)\le C m^2,\qquad m^2(C+1)\le C\,7\cdot2^b
$$
を仮定する。このとき **全ての** 非負整数 $K$ に対し、ある $1\le d\le C$ で
`Certified (m * p ^ (K * d)) p` が成り立つ。$K$ に上限はなく、
$K>0$ なら新しい根は合成数で、この形の根は非有界である。

実際 $P=(p^K)^2$ とし、$i=0,\ldots,C$ ごとに $P^i$ をその直下の
2 冪で割ると $[1,2)$ に入る。幅 $1/C$ の同じ区画に入る二点の
添字の差を $d>0$ とすれば、ある $h\ge0$ で
$$
 \frac C{C+1}<\frac{P^d}{2^h}<\frac{C+1}{C}.
$$
両側の余裕から $6\cdot2^{b+h}<m^2P^d<7\cdot2^{b+h}$ となる。
形式証明では整数の積と大小比較だけを使う。

奇数根なら下端の等号はなく両端に整数差があるので、一般に
$C=m^2$ が使える（`Certified.returns`）。
上の表の順に $C=100,23,269,822,17$ もそれぞれ検証した。
元々証人のある根からの回帰であり、指定された任意の根の被覆ではない。

```sh
lake build Yamamura.Research.BandTwoReturns
lake env leanchecker --verbose Yamamura.Research.BandTwoReturns
```
