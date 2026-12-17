# 連続する奇合成数根での判別式の独立性

[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) と
[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) の探索。
$F_n=1+\sum_{i=1}^n X^i/i$、$\Delta(m)=\operatorname{disc}(F_{m^2})$、
$C_n$ を `conductorProduct n`、$S_d=3(2^d+1)$ と書く。

## 1. Lean での結論

[`IndependentSquareBlocks.independent`](../../Yamamura/Research/IndependentSquareBlocks.lean)
を任意の自然数 $N,B$ に適用する。列の添字は

$$
I=\{b: 3\le b\le B,\ b\text{ は奇数},\ b^2>N\}.
$$

$W>B$ を一度選べば、任意の自然数 $H,T$ に対して $aW>T$ となる $a$ と $k$ が取れる。
各 $0\le j\le H$ に対し

$$
m_{j,b}=(a+j)W+b\quad(b\in I)
$$

は連続する奇数で、全て合成数。$6\cdot 2^k\le m_{j,b}^2<7\cdot 2^k$
を満たす。各根に対し素数 $p>N$ が存在し、全ての $v\ge0$ で
$\Delta(m_{j,b}p^v)$ は非平方、対応するガロア群は対称群である。
さらに空でない任意の $J\subseteq I$、任意の関数 $j:J\to\{0,\ldots,H\}$、
任意の正の約数 $D\mid N!$ に対し

$$
D\prod_{b\in J}\Delta(m_{j(b),b})\notin\mathbb Q^2.
\tag{1}
$$

同じ列から二つ取ることは許していない。例えば $B=2N+2L+1$ とすると
$b=2N+3,2N+5,\ldots,2N+2L+1$ の連続 $L$ 列が使える。$D$ には $N$ 以下の素数の任意の部分積が含まれる。
従ってそれらが生成する部分群で $\mathbb Q^\times/\mathbb Q^{\times 2}$ を割った後も独立である。位置 $j$ を全列で固定すれば、連続する奇合成数根についての主張になる。

**到達範囲**　根は全て第2帯域で検出される。特定の残余根を指定することはできず、
`odd-composite-witness` と `odd-prime-witness` は未解決のまま。
独立性は $v=0$ の判別式に対してのみ主張する。
[`TranslatedSquareBlocks.symmetric_blocks`](../../Yamamura/Research/TranslatedSquareBlocks.lean)
は別の結論で、任意長の全列を一つの共通素数で検出できる。そこでは合成数の条件を課さない。

## 2. 証明

### 全導手積への移行

[`full_sign` と `translated_product`](../../Yamamura/Research/TranslatedSquareBlocks.lean) を使う。
奇数 $n$、素数 $p\ge5$、$e\ge1$、$2p^e\le n<3p^e$ で

$$
\left(\frac{C_n}{p}\right)=\left(\frac{S_n}{p}\right).
\tag{2}
$$

$p\mid n$ も許し、両辺が零の場合も含む。円分多項式の積を等比和に戻し、
既存の第2帯域の終結式を適用すると、剰余は $S_n$ と非零平方の積になる。
$m\equiv b\bmod (p-1)$ なら $S_{m^2}\equiv S_{b^2}\bmod p$。
また奇数 $m$ で $L_n=\operatorname{lcm}(1,\ldots,n)$ とすると

$$
C_{m^2}=\left(\frac{L_{m^2}^{(m^2-1)/2}}m\right)^2\Delta(m).
$$

よって整数 $D$ を掛けた $C$ の積で記号が $-1$ なら、対応する有理数の積は非平方。
有理数の平方である整数は整数の平方であることを使うので、判別式の分母の法 $p$ での可逆性は不要。

### 符号を決める素数を無限に用意する

[`SeedPattern.tail_pattern`](../../Yamamura/Research/SeedPattern.lean)。
$d\ge4,\ d>N$ で [#994 の原始素因数](characteristic-jacobi.md) を使うと、
$S_d$ に奇付値で現れ、どの $S_i$、$0<i<d$ にも現れない奇素数 $r$ がある。
$r\le N$ なら $d-(r-1)>0$ なのでフェルマーの小定理に矛盾する。
従って法 $4N!$ で $1$ を保ったまま法 $r$ の非平方を使い、先の符号を保存して第 $d$ 列だけを調整できる。
指数を増やしながら中国剰余定理を適用し、相互法則と算術級数のディリクレの定理を使う。
各行 $i$ について、$b=i$ の列だけ負、他の列は正、全ての $D\mid N!$ で正となる素数が無限にある。

### 同じ二進区間への配置

[`PrimeBandAlignment.align`](../../Yamamura/Research/PrimeBandAlignment.lean) は次の独立な近似定理を与える。
有限個の無限素数集合にそれぞれ交わる有限素数集合 $P$ を選べて、次を満たす共通の $M=2^k$ がいくらでも大きく取れる。

$$
\forall p\in P\quad\exists e_p>0,\qquad 5M/2\le p^{e_p}\le16M/5.
$$

あらかじめ固定した任意の組については主張しない。

1. 既に選んだ素数と $2$ について、各 $\log p$ を法とする剰余を幅 $\eta$ 以下の有限個の区間に分ける。
   新しい候補素数 $q$ の整数倍列 $z\log q$ が通る箱の**集合**で色分けする。
   無限集合から同色の異なる素数 $q,r$ が取れる。
2. $\log q/\log r$ は無理数なので $u\log q+v\log r$ で任意の目標値を $\eta$ 未満の誤差で近似できる。
   $v\log r$ と同じ箱にある $w\log q$ に置き換えると、全ての既存の法で誤差は $2\eta$ 未満。
   目標を $k\log2+\log3$ に取り、法 $\log2$ で得た整数分のずれで $k$ を更新する。
   `select` は一段前の許容誤差を3分の1にしてこの操作を繰り返す。
3. 最後に $u\log2$ の列で同じ箱を無限に訪れる二項の差を取り、$k$ をいくらでも大きくする。
   対数上の誤差を $\min(\log(6/5),\log(16/15))$ 未満に取れば上の範囲に入る。
   三つ以上の対数の逆数について有理一次独立性は使わない。

$W=2(B+1)!\prod_{p\in P}(p-1)$ とする。
[`DyadicBandPlacement.fit`](../../Yamamura/Research/DyadicBandPlacement.lean) は
$10000(W+HW+B)^2+T^2<M$ で $\sqrt{13M/2}$ の直後の $W$ の倍数から始め、
全ての根の平方を $[13M/2,7M)$ に収める。$b$ は対応する根の真の約数になる。
(2) により対角だけ負の行列が実現する。$J$ の一つの添字の行を使えば (1) が従う。

比較対象は [#973](https://github.com/porarrirr/yamamura-conjecture/pull/973) の円分値の平方類、
[#934](https://github.com/porarrirr/yamamura-conjecture/pull/934) の列の選択、
[#955](https://github.com/porarrirr/yamamura-conjecture/pull/955) の有限の符号検査。
ここでは隣り合う奇数を同じ帯域に置き、実際の判別式の部分積を扱う。

## 3. 指定した短区間での定量版（紙上の証明候補）

以下は `independent` の定量化を別の方法で試みるもの。外部入力は
[Thorner–Zaman, Theorem 1.1 と (1.2)](https://arxiv.org/pdf/2108.10878)。
第1節の Lean 証明にはこの入力も GRH も含まれない。

**主張**　$0<\epsilon<1/20$ を固定する。ある $c_\epsilon>0$ があって、
$X$ が十分大きく、$1<H\le X/100$、整数 $t\ge1$ が

$$
t(t^3+\log\log X)\le c_\epsilon\log H
\tag{3}
$$

を満たすとする。$b_i=2t+1+2i$（$0\le i<t$）とする。
区間 $(X,X+H]$ に、少なくとも $H^{1-\epsilon}$ 個の互いに交わらない
$t$ 個ずつの連続する奇合成数根の組 $(C+b_i)_i$ が存在する。
各列で組を独立に選んでも、得た $t$ 個の判別式の平方類は
$8t^2$ 以下の素数の平方類で割った後に独立で、各ガロア群は対称群となる。
区間全体が二進第3四半区間の平方根の範囲にあれば、当然この制約も残る。

さらに $H\ge X^{32/37+\epsilon}$ なら各列に少なくとも $H^{1-\epsilon}$ 個の
**素数根**の選択肢を加えられる。どの列で素数根を選ぶかも自由である。
素数根の間隔を2に固定する主張は含まない。

### 外部定理の使い方

任意の小さい固定 $\delta>0$ に対し、十分小さい $\rho=\rho(\delta)>0$ を取ると、
十分大きい $x$、$2\le q\le x^\rho$、$(u,q)=1$、
$x^{32/37+\delta}\le h\le x$ に対して

$$
\#\{p\in (x-h,x]:p\equiv u\bmod q\}
\gg_\delta \frac{h}{q^{3/2}\log x}.
\tag{4}
$$

実際、同論文 (1.2) の指数 $1/2$ と定理1.1の $\lambda$ の定義から
$\lambda\gg q^{-1/2}$。例外零点 $\beta_1$ があり二次指標の値が $+1$ の場合でも、
積分区間の右半分では $y\ge x/2$ で
$1-y^{\beta_1-1}\gg\min(1,(1-\beta_1)\log(x/2))$ である。
従って $\rho<\delta/6$ なら $\lambda h/\varphi(q)\ge x^{32/37+\delta/2}$。
定理1.1で使う指数の余裕を $\delta/2$ とする。相対誤差の指数の分母は
$\log q+o(\log x)\le(\rho+o(1))\log x$ である。
$\rho$ をさらに小さくすると暗黙定数込みで相対誤差を $1/2$ 未満にできる。
素数の重みを $\log x$ で上から押さえて (4) を得る。

### 全列で使える素数と共通の法

$D_i=S_{b_i^2}$、$Y=8t^2$ とおき

$$
Q=8\prod_{2<\ell\le Y,\ \ell\ {\rm prime}}\ell\ \prod_{i<t}D_i.
$$

$\log Q=O(t^3)$。#994 の `characteristic` を $2b_i^2$ に使うと、
$D_i$ のある奇付値素数 $r_i$ で $2$ の位数が $2b_i^2$ となる。
従って $r_i>Y$ かつ $r_i\nmid D_j$（$j<i$）。法 $8$ で $1$、
$Y$ 以下の各奇素数を法として $-1$ を課し、残りの素数冪成分はまず $1$ に取る。
$i$ の昇順に法 $r_i$ の平方・非平方を選び直すと、相互法則により
$(D_i/p)$ の全符号を任意に指定する法 $Q$ の既約剰余類が得られる。
全て正の行と、各列だけ負の行を合わせて $t+1$ 個の類を使う。

$\delta=\epsilon/2$ に対する (4) を用いる。
$A=K(t^3+\log\log X)$、$e=\lfloor\log(2X^2/5)/A\rfloor$、
$P=(2X^2/5)^{1/e}$ とする。$K$ を十分大きく、次に $c_\epsilon$ を十分小さく取る。
(3) から $\log(2X^2/5)/A\ge2$ となり、$A\le\log P\le2A$。
$Q\le P^\rho$ で、さらに $\log(10e)\le2\log\log X$ だから
$x=P+P/(10e),\ h=P/(10e)$ は (4) の範囲に入る。
各類から一つずつ素数 $p$ を取る。全ての検査素数について

$$
0.4X^2<p^e\le0.4\exp(1/10)X^2<0.45X^2.
$$

よって全ての $m\in(X,X+H]$ に対して $2p^e\le m^2<3p^e$。

$W=\operatorname{lcm}_p(p-1)$、$W'=W\prod_{i<t} b_i$ とする。
$\log W'\ll tA$ なので $c_\epsilon$ を小さくすれば
$W'\le H^\eta$ とできる。ここで $0<\eta<\min(\rho,\epsilon/4)$。
また $W>4t$ で、全ての奇素数 $\ell\mid b_i$ について $p-1\equiv-2\bmod\ell$
だから $(W,b_i)=1$。$X<C\le X+H-4t$ で $W'$ の倍数となる $C$ は
少なくとも $H^{1-\epsilon}$ 個ある。(3) により $H\to\infty,\ t=o(H)$ を使った。
得られる $C+b_i$ は $b_i$ を真の約数に持つ。
素数根版では $x=X+H,\ h=H,\ q=W,\ u=b_i$ に (4) をもう一度使う。
各列で $\gg_\epsilon H^{1-3\eta/2}/\log(X+H)$ 個の素数を取れる。

どの選択でも $m_i\equiv b_i\bmod W$。従って (2) は同じ行列を与える。
$Y$ 以下の素数の任意の部分積は全行で同一の符号を持つ。これが正なら選択した列の一つだけが負の行、
負なら全て正の行を使うと、掛けた後の判別式の積が非平方と分かる。
各列の負の行では `Detects` が成立するので、既存の `Detects.tower` を $v=0$ で使える。

## 4. 有限検算

[検算コード](../../Yamamura/Research/check_translated_rank.py) は標準ライブラリだけを使う。
第3節の漸近的な定数を推定する計算ではない。$k=16384,e=560,M=2^k$、
$b=201,203,\ldots,399$ とし、$5M/2<p^e\le29M/10$ の素数を昇順に調べる。
列は541以下の100素数と $S_{b^2}$ の100個。記号の零を含む行を除外し、
負を1として $\mathbb F_2$ 上で行を追加する。階数200にならなければ失敗とする。

```sh
python3 Yamamura/Research/check_translated_rank.py
```

Python 3.12.16 での結果。候補範囲は $[642670248,642840600]$。
201素数目で階数200、採用素数の列を十進コンマ区切りにした SHA-256 は
`dad6526901519eece1c8ffce358a8d1ed93f4f31d50f07f6a0760ba7b6b08b8a`。
全ての $p-1$ と全ての $b$ の最小公倍数は4493ビット。
その倍数 $C$ に対して $13M/2<(C+b)^2<7M$ を満たす組が
少なくとも $2^{3696}$ 個ある。両端と周期の整除性を整数演算で検査する。
行列の各非零列結合で少なくとも一つの行が負になるため、
(2) と `translated_product` を通して541以下の素数の平方類を除いた後の独立性が従う。
行列計算自体は Lean 外である。

## 5. 残る問題と再開点

どの構成も選んだ根には第2帯域で負の行がある。
[残余条件](../README.md) ではそのような行は一つもない。
第2帯域の等式 (2) は零を含むため、検査失敗を非零平方と読み替えることもできない。
次に必要なのは、指定残余根で第2帯域以外から全導手積に奇付値を残す根拠、
またはその根が残余条件を満たせないことの証明である。
再検証は `lake build Yamamura.Research.IndependentSquareBlocks` と
`python3 scripts/verify.py --report .lake/align.json` で行う。
