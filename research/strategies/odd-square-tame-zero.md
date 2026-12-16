# 第2帯域の零点で整数終結式の付値 1 を証明する

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)・[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の形式化。
[先行する #801 の紙上の計算](https://github.com/porarrirr/yamamura-conjecture/blob/b34eec472e1e23a18ee932419c4827ce76f8ea26/research/strategies/band2-zero-fresh-digit.md)
のうち、素数が次数を割らず、消滅が一段で止まる場合を扱う。
[Lean コード](../../Yamamura/Research/OddSquareTameZero.lean)の名前空間は
`Yamamura.Research.OddSquare.TameZero`。

## 判定

奇数 $m\ge3$、$n=m^2$、$G=F_n'$、$A=\operatorname{lcm}(1,\dots,n)F_n$ とする。
素数 $p\ge5$ と整数 $e\ge1$ について

$$
 2p^e\le n<3p^e,\qquad p\nmid n,\qquad
 2^n+1\equiv0\pmod p,\qquad A(-2)\not\equiv0\pmod{p^2}
$$

なら $p$ は $\operatorname{Res}(G,A)$ をちょうど 1 回割る（`exact_one`）。
よって判別式は有理数の平方でなく（`Witness.nonsquare`）、ガロア群は
$S_n$ と同型である（`Witness.symmetric`）。判別式に戻すときに
平方因子がかかるため、付値 1 の対象は整数終結式である。
$m$ が素数なら第2帯域の範囲だけで $p\nmid n$ が従う。
この場合の平方性の必要条件が `prime_root_obstruction` である。

## 仕組み

法 $p$ で $A$ は $X(X+2)$ の $p^e$ 乗の非零定数倍になる。
$G(0)=1$ かつ $G(X)(X-1)=X^n-1$ だから、共通根は $-2$ のみで
$G'(-2)\ne0$。また $A'(-2)=0$ が法 $p$ で成り立つ。
$G(t)\equiv0\pmod{p^2}$ となる $t\equiv-2\pmod p$ を一次式で構成すると、
$A(t)\equiv A(-2)\pmod{p^2}$ である。

整数上で $G-G(t)=(X-t)Q$ と書く。終結式の写像との可換性と乗法性から

$$
 \operatorname{Res}(G,A)\equiv A(t)\operatorname{Res}(Q,A)\pmod{p^2}.
$$

$Q$ はモニックで、法 $p$ で $0,-2$ のどちらにも根を持たないため、
右辺の終結式は単元となる。この移し替えを `simple_contact` は
一般の整数係数多項式について証明する。

## 残る条件

$0$ は法 $p$ の平方なので、この同じ素数では従来の `Detects` は成立しない
（`Witness.not_detects`）。`symmetric_iff_remaining` により、奇平方全体の結論は
従来の `Residual` を満たし、さらに上の証人を一つも持たない根の判別式非平方性と同値。
この集合に入る根の有無や、従来の残余集合から実際に根が除かれることは未証明。
第2帯域に零点がない場合、全ての零点で $p^2\mid A(-2)$ となる場合、
$p\mid m$ の場合には別の議論が必要になる。

```sh
lake build Yamamura.Research.OddSquareTameZero
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/tame-imports.json
```
