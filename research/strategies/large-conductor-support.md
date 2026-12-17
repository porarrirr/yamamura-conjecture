# 上層の平方類を次数より大きい素数だけで区別する

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) と
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の数学的証明候補。
指定された次数での必要条件を与える。
§§1–3 の素数の個数評価は無条件で、§4 の高さの評価は零点に関する仮定を明記する。
§5 の有限例はその仮定を使わない。Lean で確認するのは §3 の有限集合の二つの不等式である。

## 1. 素数根での結論

奇素数 $q$ に対して $n=q^2$、
$F_n=1+\sum_{i=1}^n X^i/i$、$A_n=\operatorname{lcm}(1,\ldots,n)F_n$ とおく。

$$
 R=R_q(n),\qquad S=R_{q^2}(n),\qquad
 R_d(n)=\operatorname{Res}(\Phi_d,A_n).
$$

[既存の導手の恒等式](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
より $RS$ は判別式と同じ有理平方類を持つ。次が成り立つ。

1. 上層 $S$ を割る素数 $p\le n$ は、付値の偶奇を問わず高々 $q^{2/3+o(1)}$ 個。
2. リーマン予想と原始実二次 Dirichlet 指標の GRH の下で、絶対定数 $c>0$ があり、
   十分大きい任意の $q$ で $S$ が非平方なら
   $$
       \sum_{\substack{p>q^2\\ v_p(S)\ {\rm odd}}}\log p\ge c q.       \tag{1}
   $$
   従って $RS$ が平方なら、両層がそれぞれ平方であるか、**両層で同時に奇付値**
   となる次数より上の素数が (1) の量だけ必要である。
   ここで量は異なる素数の対数和である。一つの巨大素数の可能性も含む。

例えば $S$ の非平方性が一つの局所検査で分かり、かつ $p>q^2$ に限った
$\gcd(R,S)$ の根基の対数が $o(q)$ となる族では、上の仮定の下で十分大きい全項の
判別式が非平方となる。実際の最大公約数がこの上限を満たすとは証明していない。
第3四分位を含む全ての位置で同じ議論が使える。

[#589](https://github.com/porarrirr/yamamura-conjecture/pull/589) は法 $q^E$ の位数によって
候補を列挙した。ここでは一つの位数に属する素数の**積**を数え、位数の大きい側を抑える。
[#897](https://github.com/porarrirr/yamamura-conjecture/pull/897) の深さの総量とは異なり、
(1) では偶数の深さは全て消える。[#896](https://github.com/porarrirr/yamamura-conjecture/pull/896) と
[#920](https://github.com/porarrirr/yamamura-conjecture/pull/920) の向き別の条件は用いない。
本稿では向きは区別できない。

## 2. 合成数根と複数次数に共通の支持

大きい実数 $N$、奇数 $B$、$1<B\le N$ を固定する。
$\mathcal R$ は次の範囲の全ての $R_d(n)$ とする。

$$
   3N/4\le n\le N,\qquad n=m^2,\quad m\text{ は奇数},\quad B\mid d\mid n.
$$

$R_d(n)$ は正である。実際、非自明な奇数位数の根は複素共役の対に分かれ、
$F_n'=G_n=(X^n-1)/(X-1)$ と $F_n$ は
[分離性](../../Yamamura/Research/OddSquareGalois.lean) から共通根を持たない。
$B$ の単元群の指数を $\lambda(B)$、$G=\varphi(B)/\lambda(B)$ とし、

$$
 V=B/G^2,\qquad
 \mathcal L=\{p\text{ 素数}:\exists R_d(n)\in\mathcal R,\ p\le n,\ p\mid R_d(n)\}
$$

とする。複数次数で同じ素数を繰り返し数えない。$p$ の上限には、その項の次数 $n$ を使う。

$\omega$ は相異なる素因数の数、$\tau$ は約数の個数とする。無条件に

$$
 |\mathcal L|\ \ll\ \omega(B)+\tau(\lambda(B))
       \left(\frac{N}{V}+\left(\frac{N^2}{V}\right)^{1/3}
                         +\sqrt G\,N^{1/4}\right).                  \tag{2}
$$

従って $0<\epsilon<1/2$ を固定し $V\ge N^{1/2+\epsilon}$ なら、
$\sum_{p\in\mathcal L}\log p\le N^{1/2-\epsilon/3+o(1)}$。
実際 $G\le N^{1/4-\epsilon/2}$ かつ $\tau(\lambda(B))=N^{o(1)}$。
$B$ が奇素数冪なら $G=1$ で、§1 は $B=N=q^2$ の場合である。
例えば $m=q^a b$ で $q$ が奇素数、$q^a\ge m^{1/2+\epsilon}$ のとき、
$N=m^2$、$B=q^{2a}$ として $q^{2a}$ を含む導手全体を一度に扱える。

## 3. 有限集合の二つの上限

$p\le n$、$p\nmid B$、$p\mid R_d(n)$ とする。$p^e\le n<p^{e+1}$ とし、
$b=\lfloor n/p^e\rfloor$、$H_b(X)=\sum_{j=1}^b X^j/j$ とおく。
法 $p$ で $A_n$ は $H_b(X)^{p^e}$ の単元倍になる。
従って $\Phi_d$ と $H_b$ は代数閉包で非零共通根 $x$ を持つ。
$\Phi_d(X)$ は $\Phi_B(X^{d/B})$ を整数多項式として割り、
$p\nmid B$ より $x^{d/B}$ は原始 $B$ 乗根である。
従って $f=\operatorname{ord}_B(p)$ は $[\mathbb F_p(x):\mathbb F_p]$ を割り、
$H_b/X$ の次数から

$$
                 f\le b-1 <\min(p,N/p),\qquad f<\sqrt N.             \tag{3}
$$

$p\mid d$ でも $p\nmid B$ なら有効である。
また、次数以下という条件を外しても $f\mid v_p(R_d(n))$ が成立する。
実際、$\mathbb Z[X]/(\Phi_d)$ 上の $A_n$ 倍の余核の位数が $R_d(n)$ である。
その $p$ 部分を $p$ の冪でフィルターすると、各商は $\mathbb F_p[X]/(\Phi_d)$
上の加群である。各単純因子の次元は $\Phi_d\bmod p$ の既約因子の次数で、
上の原始 $B$ 乗根の議論から $f$ の倍数である。よって奇付値には $f$ が奇数であることが必要。

$f\mid\lambda(B)$ ごとに (3) を満たす $\mathcal L$ の素数を $P_f$ とする。
$U=\lfloor N/f\rfloor$、
$A_f=\{u\bmod B:u^f=1\}$ とする。単元群には位数 $\lambda(B)$ の巡回部分群があり、
各剰余類の中で解は高々 $f$ 個だから $|A_f|\le Gf$ である。
$P_f$ の元は全て $U$ 以下で、その剰余と二つずつの積の剰余は全て $A_f$ に入る。
従って

$$
 |P_f|\le (\lfloor U/B\rfloor+1)|A_f|,\qquad
 |P_f|^2\le 2(\lfloor U^2/B\rfloor+1)|A_f|.                         \tag{4}
$$

二つ目では対角も含む順序対を、その積と $p\le p'$ かどうかの一ビットに写す。
素因数分解の一意性より単射である。
[UpperSupport.support_bound](../../Yamamura/Research/UpperSupport.lean) は
素数の有限集合、上限、二種類の剰余条件から (4) の両方を証明する。

(4) の一つ目は $GN/B+Gf$ 以下、二つ目の平方根は
$O(N\sqrt{G/(Bf)}+\sqrt{Gf})$ である。
$f\le(N^2/(BG))^{1/3}$ では一つ目、その上では二つ目を使う。
$GN/B\le N/V$、$f<\sqrt N$ を使って各 $f$ で (2) の括弧内の評価となる。
$p\mid B$ を加えて (2) が従う。

## 4. 第1帯域で高さの下限を得る部分

ここで使う仮定を具体的に述べる。固定した $0<\sigma\le1/2$ に対し、全ての
実二次体の Dedekind ゼータ関数の非自明零点の実部が $1-\sigma$ 以下とする。
$\sigma=1/2$ にはリーマン予想と原始実二次 Dirichlet 指標の GRH で足りる。
この入力は本リポジトリ内の Lean では検証しておらず、#872 の特定の数値評価も仮定していない。

$\mathcal R$ の任意の非空な部分積 $W$ に対し、$e$ をその正の平方自由代表とする。
$11N/20<p<7N/10$ の全素数では $p<n<2p$ である。法 $p$ で $A_n$ は
$X^p$ の単元倍となり、$\Phi_d(0)=1$、$\varphi(d)$ が偶数であることから
$R_d(n)$ は平方単元になる。これは
[#943 §1](https://github.com/porarrirr/yamamura-conjecture/pull/943) と同じ還元である。
従って $e>1$ とすると、全てのこれらの素数は $K=\mathbb Q(\sqrt e)$ で分解する。

$(11/20,7/10)$ に台を持つ非負で非零の固定した滑らかな関数 $w$ を使う。
$\Phi(s)=\int_0^\infty w(t)t^{s-1}dt$ とする。
[OpenAI, *Primitive roots for every admissible integer base*, 式 (9.8)–(9.9)](https://mathcommunity.github.io/oai-math-revised/papers/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf#page=62)
の明示公式と単位区間の零点数の評価から、上記の仮定の下で

$$
 \sum_{\mathfrak p,\ k\ge1}\log(\mathrm N\mathfrak p)\,
 w((\mathrm N\mathfrak p)^k/N)
   = N\Phi(1)+O_w(N^{1-\sigma}\log(4e)).                             \tag{5}
$$

実際、体の次数は2、絶対判別式は高々 $4e$ であり、零点和は $\Phi$ の急減少で
この誤差に入る。残りの項は $O_w(1+N^{-1/2}\log(4e))$ である。
一方、分解する有理素数の一乗だけで素数定理から $(2+o(1))N\Phi(1)$ になる。
従ってある絶対定数 $c_1>0$ で

$$
             e>1\quad\Longrightarrow\quad \log e\ge c_1 N^\sigma.    \tag{6}
$$

$\sigma=1/2$、$V\ge N^{1/2+\epsilon}$ なら (2) から
$\sum_{p\in\mathcal L}\log p=o(\sqrt N)$。よって $W$ が非平方なら

$$
 \sum_{\substack{p\notin\mathcal L\\ v_p(W)\ {\rm odd}}}\log p
          \ge (c_1/2)\sqrt N.                                       \tag{7}
$$

この和に現れる $p$ は、実際に割っている全ての選択された項の次数より大きい。
従って一つの次数で考えれば、$p>n$ への奇付値ベクトルの制限は、
該当する導手の生成する平方類の部分群で単射である。どの部分積が非自明かを
あらかじめ指定する必要はない。複数の次数を混ぜる場合、共通の切断点としては
選んだ次数の最小値が使える。最大値を超えることまでは示していない。
$B=N=q^2$ として (1) を得る。

### 偶数 $q-1$ の奇数部分が小さい場合

$q-1=2^j h$、$h$ は奇数とする。$B=N=q^2$ の場合、(3) の $f$ は $q$ 未満である。
奇付値の場合 $f$ は奇数なので $h$ を割る。従って $p\ne q$ で $p\le n$ なら
$p^h\equiv1\bmod q^2$ が奇付値に必要である。これには高々 $h$ 個の剰余しかなく、
$q$ は法 $q$ での単項式への還元から $S$ を割らない。
従って小さい側の奇付値の対数和は高々 $2h\log q$ である。

ここで $\sigma=10^{-6}$ は同じ外部論文の
[定理 1.2](https://mathcommunity.github.io/oai-math-revised/papers/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf#page=3)
を使っても得られる。実際、$K$ を含む $\mathbb Q(\zeta_{12e})$ に自明指標で適用すればよい。
$K$ 上アーベル拡大なのでゼータ関数の商は整な非自明 Hecke $L$ 関数の積であり、
$K$ での零点は円分体に引き継がれる。
この入力では $h\le q^{10^{-6}}$ を満たす十分大きい $q$ に対し、
(1) の右辺を $c q^{2\cdot10^{-6}}$ として同じ結論が従う。
この条件を満たす素数の無限性は仮定も主張もしない。

## 5. 149 ビットの一つの平方次数での無条件検算

[検算コード](../../Yamamura/Research/check_large_conductor_support.py) を用い、
第3四分位の次数を次のように選ぶ。

$$
 q=3\cdot 2^{66}+1=221360928884514619393,\quad
 m=105q=23242897532874035036265,\quad B=q^2,\quad n=m^2.
$$

次の二つは有限計算と §§2–3 の代数的事実だけで従う。§4 の零点に関する仮定は使わない。

* $d\mid n,\ d>1$ の **80 個全て** の $R_d(n)$ の平方類は独立である。
  全積は非平方なので[奇平方での同値定理](../../Yamamura/Research/OddSquareReduction.lean)
  からガロア群は $S_n$ である。
* $B\mid d\mid n$ の **27 個** の $R_d(n)$ は、素数 $p>n$ の付値の偶奇だけでも独立である。
  これは27個の任意の非空積を同時に扱う。全80個の積の奇付値が次数より上にあるかは別問題である。

### 小さい側を全て覆う集合

$5^{(q-1)/2}\equiv-1\bmod q$ を検査する。任意の素因数の法で 5 の位数は
$2^{66}$ の倍数だから素因数は $\sqrt q$ より大きく、$q$ は素数である。
$B\mid d$ で $p\ne q$ が小さい側の奇付値を持てば、(3) と
$\varphi(B)=3\cdot2^{66}q$ から $f$ は $1,3,q,3q$ のいずれか。
$p=2$ は単項式還元で除かれる。
各行について $f<p\le\lfloor n/f\rfloor$ の次の全ての剰余を走査した。

| $f$ | 法 | 条件 | 絞り込み後の件数 |
|---:|---:|:---|---:|
| $1$ | $B$ | $p\equiv1$ | 123 |
| $3$ | $B$ | $p^3\equiv1$ | 123 |
| $q$ | $q$ | $p\equiv1$ | 197 |
| $3q$ | $q$ | $p^3\equiv1$ | 200 |

後二行では $\mathbb F_q^\times$ の位数が $q$ と互いに素であることを使う。
三乗根はそれぞれ法 $q$、法 $B$ で相異なる三つを確認すれば全てである。
奇数で $p^f\equiv1\bmod B$、$2^{p-1}\equiv1\bmod p$ のものだけを残し、
重複を除き $q$ も加えた集合 $C$ の大きさは 543。素数と断定する必要はない。
上記の27導手の小さい側の奇付値素数は全て $C$ に入る。

### 実際の終結式の符号

小さい順に $7\bmod8$ の素数 $\ell$ で
$2\ell^a<n<3\ell^a$ となる正整数 $a$ があり、$C$ の全ての元と互いに素なものを
703 個取った。最大は 2,112,727 である。各 $\ell$ では
$A_n$ は単元倍を除いて $(X(X+2)/2)^{\ell^a}$ に還元される。
$d>1$ で $\varphi(d)$ は偶数、$\Phi_d(0)=1$ なので $R_d(n)$ と
$\Phi_d(-2)$ の二次指標は等しい。
$2$ の位数が奇数なので全 $t\mid n$ で $1+2^t\ne0\bmod\ell$ である。

$1+2^t=3\prod_{1<d\mid t}\Phi_d(-2)$ により、$t$ の小さい順に二次指標のビットを復元した。
負符号を 1 とし、$C$ の各元と $R_d(n)$ の列ベクトルからなる二元行列の階数は次の通り。

| 列集合 | 階数 |
|:---|---:|
| $C$ | 543 |
| $C$ と上層27列 | 570 |
| 全80導手 | 80 |
| $C$ と全80導手 | 623 |

上層の非空積の奇付値が $p\le n$ にしか無ければ、正値性からその平方類は $C$ の
一部の積で表せる。このとき上層の列の空でない和が $C$ の張る部分空間に入るため、
階数差 27 に反する。全80導手の積では 356 個の負符号を得た。
この有限例で大きな素数そのものを列挙する必要はない。

### 再現

Python 3.12.16、標準ライブラリのみ。整数演算を用いた。
Lean は 4.36.0、Mathlib はリポジトリ指定版。

```sh
python3 Yamamura/Research/check_large_conductor_support.py
lake build Yamamura.Research.UpperSupport
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/upper-support.json
```

残るのは、指定された残余根ごとに全積の平方性を排除すること。
上層の非平方性が分かっても、別の導手による大きな素数での相殺が残る。
