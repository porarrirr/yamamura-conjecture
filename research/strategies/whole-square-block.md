# 一つの二進区間に含まれる全奇平方次数

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) と
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の共通の判定。
$n=m^2$、$m$ は奇数とする。[Lean の結論](../../Yamamura/Research/OddSquareBlock777.lean)
は次の二つである。

* `block777`（`odd-lift-block777`）は $L=3\cdot 2^{777}\le n<U=7\cdot 2^{776}$
  なら [`Detects m p`](../../Yamamura/Research/OddSquareCriterion.lean)
  を満たす素数 $p$ が存在することを示す。したがって、各 $m$ について
  同じ $p$ を使い、既存の `Detects.tower` から全ての $(mp^a)^2$ にも結論が及ぶ。
* `dyadic778`（`odd-dyadic778`）は $2^{778}\le n<2^{779}$ の全域で
  $\operatorname{disc}(F_n)$ が有理数の平方にならず、
  $\operatorname{Gal}(F_n/\mathbb Q)\simeq S_n$ となることを示す。
  この区間中、上位3ビットが $110$ になる部分が正確に $[L,U)$ である。
  残りには既存の `outside` を適用し、`galois_iff` で結論を得る。

両方とも根の素因数分解への仮定はない。対象の奇数根の個数は、前者で約
$6.19\cdot10^{115}$、後者で約 $2.61\cdot10^{116}$ である。
個数は下の Python による整数平方根の計算で、Lean の主張に不要である。

## 残った剰余を一段ずつ持ち上げる

[一般補題](../../Yamamura/Research/OddSquareLift.lean) では $L\le n<U$ に
検出素数がないと仮定し、法 $T$ のリスト $S$ が $n\bmod T$ を含むことを保つ。
初期値は $T=8$ と $S=[1]$。各段のデータは素数 $r$、組 $(p,e)$ の列、
次のリスト $S'$ である。各組には

$$
p\ge5\ \text{は素数},\qquad e>0,\qquad
2p^e\le L,\qquad U\le3p^e,\qquad 2^{Tr}\equiv1\bmod p
$$

を要求する。$a\in S,\ 0\le j<r$ の全てで $b=a+Tj$ を調べる。
$b\notin S'$ なら、次のどちらかを証明書の検査で確認する。

1. $b$ が法 $r$ で非平方である。実際の $n\bmod Tr$ は法 $r$ で平方なので除ける。
2. ある組の素数 $p$ で $3(1+2^b)$ が非平方である。
   $n\bmod Tr=b$ なら周期条件から $2^n\equiv 2^b\bmod p$ となり、
   その $p$ が区間条件も満たす検出素数になって矛盾する。

$n\bmod Tr=n\bmod T + T(\lfloor n/T\rfloor\bmod r)$ なので見落としはない。
$r$ が $T$ を割る場合も同じ式でよく、中国剰余定理の互いに素という条件は使わない。
最初の段は $r=7$、組は $(29,160)$ と $(113,114)$ で、
法 $56$ で $1$ だけが残る。次の $r=13$ では $1,169,393$ が残り、
一時的に候補を増やすことを許している。

全120段で調べた持ち上げは24,708通り。平方条件で12,193通り、
その後の符号で12,376通りを落とし、どの段でも残る剰余は7個以下だった。
各段を通過した剰余の延べ数は139個である。最後は $S=[1]$ で、
**$T\ge U$** を Lean が整数比較する（$T/U\simeq1.10327$）。
従って $n=n\bmod T=1$ となり $L\le n$ と矛盾する。

[先行する #893](https://github.com/porarrirr/yamamura-conjecture/pull/893)
は二つの帯域を用い、繰り返し現れる区間で一つの剰余を残す。
今回は一つの区間を固定し、第2帯域だけで法をその区間の上端まで伸ばす。
区間を大きくしたときに、同じ素数の組が使えたり、十分な法まで届いたりするとは限らない。
実際、固定した有限個の素数だけなら、全ての $p-1$ の公倍数を $D$ として
$m\equiv1\bmod 2D$ のとき、各符号の判定値は $9\bmod p$ になる。
他の区間での残余根の排除、特に任意の指数に対して十分な周期を持つ素数を
選ぶことは未解決である。

## 探索と再検査

Python 3.12.16 の標準ライブラリで、次の二つをリポジトリ直下から実行する。

```sh
python3 Yamamura/Research/search_block777.py
python3 Yamamura/Research/check_block777.py
```

探索は上記の区間に共通の帯域条件を満たす $5\le p\le12\,000\,000$
の全素数10,792個を整数の二分探索とエラトステネスの篩で求める。
$d=\operatorname{ord}_p(2)$ として $r=d/\gcd(d,T)$ が600以下の素数になる組を
$r$ ごとに集める。一段で候補数を減らせそうな最大6群を試し、
法の増加に対して候補数の増加が小さい群を優先する。乱数の種は0。
この選択は発見のための手順で、最適性は主張しない。
選ばれる744個の異なる素数（最大7,661,837）と順序を Lean の表と照合する。

別の検査は表だけを読み、試し割りで素数性、直接の冪剰余で周期、
平方の列挙と平方剰余の相互法則で各段の残りを再計算する。
$[A,B)$ の奇数根の個数は $\lfloor\sqrt{A-1}\rfloor+1$ 以上の最小の奇数から
$\lfloor\sqrt{B-1}\rfloor$ までを数える。

Lean 4.36.0 と指定の Mathlib で `lake build Yamamura.Research.OddSquareBlock777` を実行する。
Lean は小さい約数がないことを階乗との最大公約数で確認し、オイラーの規準で
非平方性を検証する。`EffectiveGrhNonsquareFinite` から使うのは法付き冪計算と
その正しさで、解析的な評価を仮定しない。
`decide +kernel` の検査は剰余が $[1]$ に戻る箇所で16個の定理に分割した。
初回に1,120通りを試したビルドは7.6秒、最大 RSS 1,865,844 KiB。
Python の出力や探索の正しさは Lean に仮定として渡さない。
