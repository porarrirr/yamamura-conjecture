# 底 2 の原始素因数定理から第2帯域の補助整数まで

[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の形式化。
[Granville, Theorem 1](https://arxiv.org/pdf/1212.6306#page=2) の底 2 の場合を、
符号付きの互除法と標数 2 の有限和から Lean で証明した。
[前稿 #976](https://github.com/porarrirr/yamamura-conjecture/blob/d034a288b1a6fbe37be8c3dd37c9220d0c8393ad/research/strategies/odd-cyclotomic-period.md)
の奇数導手に対する区間の議論を両方の符号と偶数導手にも適用する。
互除法で逆元が現れることについては Granville の Lenstra への謝辞も参照。

## 証明した命題

[CharacteristicRepunit.lean](../../Yamamura/Research/CharacteristicRepunit.lean) の
`characteristic` は $k>1$, $k\ne6$ なら
$$
 \exists p\text{ 素数},\qquad v_p(2^k-1)\text{ は奇数},\qquad
 p\nmid 2^i-1\quad(0<i<k)
$$
を主張する。$2^6-1=3^2\cdot7$ で 7 は指数 3 にも現れる。
`seed_private` は $d>3$ なら $3(2^d+1)$ に、それより小さい正の添字の同じ形の整数を
一つも割らない奇付値素数があることを示す。平方自由性や素因数の個数への制限はない。

## 符号付きの互除法

$d\ge4$ のとき $M=2^d+1$ に対し $j=2i+1$ として
$J_i=(\frac{2^j-1}{M})$ を使う。奇数 $d\ge3$ では $M=2^d-1$ に対し
$J_i=(\frac{2^j+1}{M})$ も使う。以下ではこの順に正側・負側と呼ぶ。

[SignedEuclid.lean](../../Yamamura/Research/SignedEuclid.lean) は
$a=Au+Bv,\ b=Cu+Dv,\ AD-BC=\pm1$ を保ち、$b$ は奇数とする。
正側では $(a,b)=(d,j)$、負側では $(a,b)=(j,d)$ から始める。
分子・分母の指数が $(u,v)$ のとき、それぞれ $D,C$ が奇数なら $+1$、偶数なら $-1$ を
2 冪に足す。$u,v\ge2$ なら少なくとも一方が法 4 で 1 なので交換できる。
$u>v$ なら $u$ を $u-v$ に、$(B,D)$ を $(B+A,D+C)$ にする。
剰余で負号が付くのは分母が法 4 で 1 の場合に限る。

* $u=v$ で終わるときは共通の奇数指数が 3 以上で記号は 1。
* $u=1$ で終わるときは $2B\le a,\ 2D\le b,\ aD-bB=\pm1$ で記号は $(-1)^D$。
  $D$ が奇数なら分子は 3、分母は法 12 で 5 または 7 になる。

[JacobiInterval.lean](../../Yamamura/Research/JacobiInterval.lean) では、
$jx=dy+1$, $2|x|<d$ ならこの短い係数の一意性から記号が正側で $(-1)^y$、
負側で $(-1)^x$ になる。$d=cr$、$r\mid c$、$r\ge3$ は奇数として
$j=1+2ci$, $0\le i<r$ とすれば $x=1-2ci+wd$ とできる。
$w=0,1,2$ のうち中央の値を取るのは $r<4i<3r$ の区間だけである。
$y=wj-4(c/r)i^2$ なので、符号ビットはこの区間の指示関数またはその補数となる。

## 全ての短周期の排除

[JacobiSeparation.lean](../../Yamamura/Research/JacobiSeparation.lean) の
`separation` は $[J_i=-1]$ が、各々がある奇素数 $p\mid d$ に対して
$d/p$ を周期に持つ列の有限和にならないことを標数 2 で示す。

$r^2\mid d$ となる最大の奇数 $r$ を取る。$p\nmid r$ なら $d=pt$ で $p\nmid t$。
$2tu+1$ を $p$ の倍数とし、$L(i)=i+tu(2i+1)$ とする。各列 $f$ を
$f(i)+f(L(i))$ に置き換えると、周期 $t$ の列は消え、他の列の既存の周期は保たれる。
左辺は $p\mid 2L(i)+1$ による $J_{L(i)}=1$ で変わらない。
有限集合に関する帰納法で $p\mid r$ の項だけが残る。

$r=1$ なら右辺は空になり、`some_negative` に矛盾する。
$r>1$ なら $i$ を $ci$ に制限する。残る全ての列の周期はある $r/p$ である。
$\overline{\mathbb F}_2$ の原始 $r$ 乗根 $z$ で重み $z^i$ を掛けて一周期を足せば
右辺は零、左辺は長さが正かつ $r$ 未満の連続区間の等比和で非零となる。

最後に `factor_bits` で記号を奇付値素数の記号の和に直す。
負側の素因数で 2 の位数が $d$ より小さければ、ある奇素数 $p\mid d$ で $d/p$ が周期。
正側の素因数では位数は $2d$ を割って $d$ を割らず、$2d$ 未満なら同じく
$d/p$ が周期になる。よって少なくとも一つの素因数は最大の位数を持つ。
指数 2 と 4 は直接計算し、偶数指数 $2d$ では $2^{2d}-1=(2^d-1)(2^d+1)$ で結ぶ。

## 接続と残る目標

[#973 の固定ソース](https://github.com/porarrirr/yamamura-conjecture/blob/c1aa5fd5988a73d31e6ac2bb842a9304a4aa4f4d/Yamamura/Research/GranvilleConductors.lean)
を別途読み込むと、次の適用をそのまま検査できる。両者を同時に読み込む検査は
このブランチだけの標準監査とは別に行った。#973 のコードは複製していない。

```lean
open Yamamura.Research
theorem checkedInput : GranvilleConductors.RepunitInput :=
  CharacteristicRepunit.characteristic
theorem checkedIndependence (S : Finset ℕ) (hs : S.Nonempty)
    (h : ∀ i ∈ S, 1 < i ∧ Odd i) :
    ¬ IsSquare (∏ i ∈ S, GranvilleConductors.atom i) :=
  GranvilleConductors.independent checkedInput S hs h
```

これは $|\Phi_d(-2)|$ の独立性である。
実際の次数 $n=m^2$ で第2帯域の負符号を得るには、検査素数 $\ell$ が
$2\ell^e\le n<3\ell^e$ に入る必要がある。特に $2$ の位数が $2n$ の原始素数は
$\ell\ge2n+1$ なので、それ自身を検査素数にはできない。
指定した残余根に対する全導手積の奇付値は未解決である。

```sh
lake build Yamamura.Research.CharacteristicRepunit
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/binary.json
```
