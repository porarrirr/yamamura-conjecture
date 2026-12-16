# 第2帯域の一つの零点で判別式の平方類を決める

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) の素数根を対象とする。
[#801](https://github.com/porarrirr/yamamura-conjecture/pull/801) は第2帯域の零点における任意深度の付値と単元符号を紙上で計算し、
[#921](https://github.com/porarrirr/yamamura-conjecture/pull/921) は単純な零点から対称群を導く段階を Lean で検証した。
本稿は非分岐の場合に、任意深度の整数終結式とその単元符号から、固定した有理判別式とガロア群へ至る部分を形式化する。

## 指定した次数での判定

奇数 $m$、$n=m^2$、素数 $p\ge5$、$e\ge1$ に対し $2p^e\le n<3p^e$、$p\nmid m$ とする。
$(-2)^n\equiv1\pmod p$ の場合を扱う。$L=\operatorname{lcm}(1,\ldots,n)$、$A=LF_n$、$G=(X^n-1)/(X-1)$、$R=\operatorname{Res}(G,A)$、$c=L/(2p^e)\bmod p$ とおく。
素数根 $m=q$ では $p\nmid q$ が帯域から従う。

任意の $k\ge0$ に対し、$t\equiv-2\pmod p$、$t^n\equiv1\pmod {p^{k+1}}$ となる整数を取る。
例えば $t=(-2)^{p^k}\bmod p^{k+1}$ が使える。
各精度で

$$
p^{k+1}\mid R\quad\Longleftrightarrow\quad p^{k+1}\mid A(t).
$$

$A(t)=p^k a$ なら $R=p^k y$ を満たす整数 $y$ があり、

$$
 12y\equiv c^{n-2} n a\pmod p.
$$

従って $p\nmid a$ なら $v_p(R)=k$ である。$R$ の平方性には、$k$ が偶数であり、$3ca\bmod p$ が平方であることの両方が必要になる。
どちらかが破れれば $\operatorname{Disc}(F_n)$ は非平方で、素数根 $q$ では
$\operatorname{Gal}(F_{q^2}/\mathbb Q)\simeq S_{q^2}$ が従う。
Lean の各段階は `explicit_lift`、`tame_divides_iff`、`divided_resultant`、`square_requires_even_and_square_unit`、`prime_square_symmetric` にある。[Lean ソース](../../Yamamura/Research/TameBandSquareclass.lean)

## 補因子の計算

$G-C(G(t))=(X-t)Q$ と割る。$G(t)\equiv0\pmod {p^{k+1}}$ なので、整数終結式の積公式から
$R\equiv A(t)\operatorname{Res}(Q,A)\pmod {p^{k+1}}$ を得る。
法 $p$ で $A=[cX(X+2)]^{p^e}$、$G=(X+2)Q$ であり、$2Q(0)=1$ となる。
$(X-1)G=X^n-1$ を微分して $-2$ を代入すると $6Q(-2)=n$ を得る。
従って補因子は $c^{n-2}Q(0)Q(-2)=c^{n-2}n/12\pmod p$ である。
これは $p\nmid n$ のとき単元となる。付値が偶数のときも、この補因子を含む符号が必要になる。

## 実際の調和値を用いた検算

精度 $p^{k+1}$ で $k\le e$ なら、次数を $b<3p^k$ に縮めて同じ符号を検査できる。
$J=p^{e-k}$、$b=\lfloor n/J\rfloor$、$D=\operatorname{lcm}(1,\ldots,b)$ とおく。
$L=JDd$ を満たす整数 $d$ があり、$p\nmid d$ である。$i$ が $J$ の倍数でなければ $p^{k+1}\mid L/i$、
$i=Jj$ なら $L/i=dD/j$ なので

$$
V=A_b(t^J)+(J-1)D,\qquad A_n(t)\equiv dV\pmod {p^{k+1}}.
$$

$c=d\,D/(2p^k)$ である。$V\equiv p^kv\bmod p^{k+1}$ かつ $v\ne0\bmod p$ なら、
$3ca$ の平方性は $3(D/(2p^k))v\bmod p$ の平方性と同値になる。
元の次数の最小公倍数はこの検査から消える。$m=675,\ p=11$ なら、$n=455625$、
$k=2$、$t=735\bmod1331$ に対し $b=342$、$V\equiv968=11^2\cdot8\bmod1331$、
$D/(2p^k)\equiv3\bmod11$ であり、$3\cdot3\cdot8\equiv6\bmod11$ は非平方となる。
この実例の整数計算、非平方単元からの判別式の判定、$S_{455625}$ への接続は
`symmetric_675_at_eleven` で Lean のカーネルが検証する。主枝で既に証明されている有限検証範囲の内部で、付値が偶数の独立な証明を与える。
一方、素数根 $q$ の第2帯域の零点では [#921](https://github.com/porarrirr/yamamura-conjecture/pull/921) の位数の制約から $e=1$ である。
合成数根のこの次数圧縮と、深い素数根を扱える最初の判定の適用範囲は異なる。[圧縮の Lean ソース](../../Yamamura/Research/TameBandCompression.lean)

数値計算では $B=p^e F_n$、$u=B(t)/p^k\bmod p$ と書く。
$A=(L/p^e)B$ により $3ca\equiv 6c^2u\pmod p$ となるため、調べる単元符号はルジャンドル記号 $(6u/p)$ である。
表は有限精度の整数代表を用いた計算である。$m=83$ の行は $2657\mid 2^{83}+1$ から得た。ほかの4行は #801 の実例を再検算した。素数根は $m=5,83$ であり、いずれも有限検証済みの範囲に属する。

| 根 $m$ | 素数 $p$ | 付値 $k$ | $u$ | $(6u/p)$ | この素数で判定できること |
| ---: | ---: | ---: | ---: | ---: | --- |
| 5 | 11 | 1 | 5 | −1 | 奇付値 |
| 83 | 2,657 | 1 | 224 | −1 | 奇付値 |
| 675 | 11 | 2 | 5 | −1 | 偶付値でも単元が非平方 |
| 1,895 | 11 | 2 | 7 | +1 | この素数では局所平方 |
| 324,481 | 59 | 3 | 42 | +1 | 単元が平方でも奇付値 |

Python 3.12.16・SymPy 1.14.0 で `python3 Yamamura/Research/check_tame_band_squareclass.py` を実行する。
また次数 $25,45,91,105,119$ に対し、各3精度で全多項式の整数終結式を独立に計算した。
同じ法 $p$ での多項式を保ちながら定数を変え、指定した分割桁を実現した45件を追加対照とした。実際の定数項を用いる検算は15件である。

## 残る命題

指定された残余素数根 $q$ の全てでこの条件を破る素数が存在するか、該当する零点が存在しない場合に別の証人を構成する必要がある。
例えば $q=29$ は第2帯域で該当する零点を持たない。この根は有限検証済みの範囲にあり、全素数根で零点の存在を仮定するとこの例で破れる。[#242](https://github.com/porarrirr/yamamura-conjecture/pull/242)
