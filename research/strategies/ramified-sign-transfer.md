# 大きい分岐素数で奇平方の判別式を判定する

[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の合成数根に関する形式化。
[固定多項式](../../Yamamura/Target.lean) を $F_n=1+\sum_{j=1}^n X^j/j$、
$L_n=\operatorname{lcm}(1,\ldots,n)$、$G_n=\sum_{i=0}^{n-1}X^i$ とする。
定数項の有無を分けて

$$
H_d=\sum_{j=1}^d (L_d/j)X^j,\qquad
T_d=\operatorname{Res}(G_d,H_d),\qquad
C_n=\operatorname{Res}(G_n,L_n F_n)
$$

と書く。$C_n$ は非自明な全導手の整数終結式の積である。

## 1. 指定した根での条件

[`RamifiedSign.ramified_sign` と `symmetric`](../../Yamamura/Research/RamifiedSign.lean)。
奇素数 $q$、奇数 $1\le d<q$、$e\ge1$ について $q\nmid H_d(1)$ なら

$$
\left(\frac{C_{dq^e}}q\right)=\left(\frac{T_d}q\right).
\tag{1}
$$

$T_d$ の記号が零でもよい。$m=u q^v$、$u\ge3$ は奇数、$v\ge1$、$d=u^2<q$
とする。$q\nmid H_d(1)$ と $(T_d/q)=-1$ だけで、
$\operatorname{disc}(F_{m^2})$ は有理数の平方にならず、ガロア群は $S_{m^2}$ になる。
$q$ は $C_{m^2}$ を割らない。実際にこの積を奇付値で割る素数は別にある。

**証明**　$n=dq^e$、$Q=q^e$ とすると $L_n=c L_d Q$、$q\nmid c$。
これは $jQ\mid L_n$（$1\le j\le d$）と $n<q^{e+1}$ から従う。
法 $q$ で $L_n F_n=c H_d^Q$。定数項も $Q$ の倍数でない指数の係数も零になる。
また $G_n=(X-1)^{Q-1}G_d^Q$。従って

$$
C_n\equiv c^{n-1}
 \big(H_d(1)^{Q-1}T_d^{Q}\big)^Q\equiv c^{n-1}T_d\pmod q .
$$

$n-1$ は偶数。$n=m^2$ なら
[全導手積の恒等式](../../Yamamura/Research/TruncatedLogConductorProduct.lean) で
$C_n=(L_n^{(n-1)/2}/m)^2\operatorname{disc}(F_n)$。既存の `galois_iff` を使う。
$q$ では $q^{2v}$ の先頭係数が $u^2\ge9$ なので第2帯域には入らない。

[旧 #291](https://github.com/porarrirr/yamamura-conjecture/commit/6196872bc696de245c48d18a3b283b9b4176e3fa)
の幾何級数の分解と比較した。旧版にあった非消滅の場合の持ち上げを、現在の全導手積と
定数項を除いた整数終結式の間の等式 (1) として接続した。
[#292](https://github.com/porarrirr/yamamura-conjecture/pull/292) の特異な値での単数の議論は使わない。
[#566](https://github.com/porarrirr/yamamura-conjecture/commit/fcf7861d87715d2843c2d30fc632d5cb0df9d171)
は定数項を除くノルムの法8での値から第3四半区間外の一つの基点を扱う。
次節では第3四半区間**内**の任意個の基点で同じ $q$ を使う。

## 2. 有限上限までの第2帯域検査と分岐素数を分離する

[`CommonRamifiedTowers.common`](../../Yamamura/Research/CommonRamifiedTowers.lean) は、
任意の自然数 $Y,L,T$ に対して $U>T$ を選び、
$u_i=U+2Y!\,i$（$0\le i<L$）を全て奇合成数とする。
任意に大きい一つの素数 $q>Y$、$q>u_i^2$ が取れ、全列で以下が成立する。

- 全ての $v\ge1$ で $m_i=u_iq^v$ には `Detects mᵢ q` が成立しないが、
  $(C_{m_i^2}/q)=-1$、判別式は非平方、ガロア群は対称群。
- いくらでも大きい共通の $v$ と、全列共通の $r$ を取って
  $6\cdot2^r<m_i^2<7\cdot2^r$ とできる。同じ $v$ で、全ての $p\le Y$ について
  `Detects mᵢ p` が成立しない。

**構成**　[#995 の符号行列](translated-square-blocks.md) で全て負の一行を取る。
$F=Y!$ としてオフセットを $1+2F(i+1)$ とし、$F+1$ 組の中から平行移動量が
$F$ の倍数になるものを選ぶ。$u_i\equiv1\bmod F$。同じ第2帯域素数 $p$ で
$(C_{u_i^2}/p)=-1$ となる。$p\mid L_{u_i^2}$ なので定数項を消しても記号は不変であり、
$(T_{u_i^2}/p)=-1$。ここまでが `cores` と `norm_sign` である。

`transfer` は一般の同時非零符号を扱う。有限個の奇数 $d$ について
$q\equiv p\bmod 4\prod_d |T_d|$ と取る。符号の非消滅から既約な合同類であり、
ディリクレの定理で $q$ を全ての $d$ と全ての $H_d(1)>0$ より大きくできる。
ヤコビ記号の分母の周期性で元の全符号を転写できる。(1) により全ての正指数に同時に移る。

[`DyadicReturn.common`](../../Yamamura/Research/DyadicReturn.lean) は、
整数 $x>0$ と $0\le A<B$ に対して、いくらでも大きい $j$ と適当な $s$ で、
$A<n<B$ の全整数について $A\,2^s<nx^j<B\,2^s$ とする。
$c_i=\lfloor B x^i/2^{\lfloor\log_2(x^i)\rfloor}\rfloor$ は $B\le c_i<2B$ なので、
同じ値を取る離れた二項の比を使えばよい。元の平方は奇数なので第3四半区間の下端とは一致しない。
$x=q^{2\varphi(F)}$ に適用すると $v=\varphi(F)j$、従って $m_i\equiv1\bmod F$。
$p\le Y$ が5以上の素数なら $p-1\mid F$ なので $3(2^{m_i^2}+1)\equiv9\bmod p$。

## 3. 小さい素数での局所平方性への帰結（紙上）

前節の構成で $Y$ を $Z=Y^Y$ に置き換え、$Y\ge2$、$T>Y$ とする。
帰還時の $m$ は $1\bmod Z!$ となる。このとき $n=m^2$ について
$C_n$ は全ての素数 $\ell\le Y$ で局所的な単元平方となる。この段落の一般の先頭桁での推論は未形式化。

実際、奇素数 $\ell\le Y$ で $\ell^a\le n<\ell^{a+1}$、$b=\lfloor n/\ell^a\rfloor$ とすると
$L_nF_n$ は法 $\ell$ で $\sum_{j=1}^b X^j/j$ の $\ell^a$ 乗の非零定数倍となる。
各根 $\alpha$ はある $1\le f\le b$ について $\mathbb F_{\ell^f}$ に属する。
$\alpha\ne0,1$ なら $\ell^f-1\le Z$ より $\alpha^n=\alpha$、ゆえに $G_n(\alpha)=1$。
$\alpha=0$ では自明、$\alpha=1$ でも $n\equiv1\bmod\ell$ で同じ。
$G_n$ の次数は偶数でモニックなので、右辺多項式の次数が落ちても終結式は非零平方になる。
ヘンゼルの補題で局所平方性が従う。2では
[`res_G_Q_mod_eight`](../../Yamamura/Research/DyadicDiscriminantMod8.lean) による
第3四半区間の値 $1\bmod8$ を使う。
従って $C_n$ を奇付値で割る素数は $Y$ より大きい。これは構成した根に関する結論である。

## 4. 整数演算の検算

[`check_ramified_transfer.py`](../../Yamamura/Research/check_ramified_transfer.py) で
$u=17$、$k=2515$、$q=a2^{640}+1$（$0<a<2^{640}$、奇数）、$m=17q$ を扱う。
探索では $13\cdot2^{k-1}$ に対する検査素数の周期の奇数部分で $17q\equiv1$ を課した。
再現にはコード中の添字102を使う。$3^{(q-1)/2}\equiv-1\bmod q$ を直接確認する。
任意の素因数で3の位数は $2^{640}$ の倍数なので、全ての素因数が $\sqrt q$ より大きく、$q$ は素数。

```sh
python3 Yamamura/Research/check_ramified_transfer.py
lake build Yamamura.Research.CommonRamifiedTowers
python3 scripts/verify.py --report .lake/ramified.json
```

Python 3.12.16、標準ライブラリのみ。$q$ は1255ビット、$m$ は1259ビット、$n=m^2$ は2518ビット。
$6\cdot2^k<n<7\cdot2^k$。$5\le p\le10000$ の1227素数中、59個が第2帯域に入り、
全てで $3(2^n+1)\equiv9\bmod p$。法 $q$ で $H_{289}(1)\ne0$、
$(T_{289}/q)=-1$ を多項式の互除法で検査する。$T_{289}\bmod q$ の十進表示の SHA-256 は
`9f3f15bfbcf8e7780211504398102d25fbf7e77ab41229f6d5e710834dde12dd`。
素数性、帯域、終結式のこの有限計算は Lean 外である。

上限を延長すると最初の検出素数は $10709$、指数188である。
従ってこの具体例は残余根ではない。第2節でも $Y$ を変えると根が変わる。
最初に残る問題は、指定した一つの残余根で全導手積の非平方性を保証すること。
(1) は $u^2<q$ を満たす素因数がない場合、$q\mid H_{u^2}(1)$ の場合、
または記号が負にならない場合を決定しない。
