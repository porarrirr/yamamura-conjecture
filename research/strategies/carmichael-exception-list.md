# 単元群の指数から相殺候補の多い奇数根を逆に列挙する

[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) の合成数根に関する数学的証明案。
[有限探索の Lean ファイル](../../Yamamura/Research/CarmichaelExceptionList.lean) ・
[整数検算](../../Yamamura/Research/check_carmichael_exception_list.py)

## 1. 結論

奇数 $m>1$, $n=m^2$, $L_n=\operatorname{lcm}(1,\ldots,n)$ とする。
$F_n=1+\sum_{i=1}^n X^i/i$ とし、$1<d\mid n$ で
$R_d=\operatorname{Res}(\Phi_d,L_n F_n)$ を考える。導手を変えても次数と定数項は固定する。
$\lambda$ を Carmichael 関数とし
$$
 T(m)=\lambda(m^2)/m,\qquad I(d)=\varphi(d)/\lambda(d)
$$
と置く。奇数根では $T(m)$ は正整数である。

$1\le B\le m$, $1\le C\le m$ とする。次の二集合の和集合を $P_m(B,C)$ と書く。

* ある $d\mid n$, $d>1$, $n/d\le B$ について $R_d$ を割る素数 $p\le n$。偶付値を含む。
* $p>n$ で、これらの導手の**いずれか**について $p\operatorname{ord}_d(p)\le Cn$ となる素数。終結式の整除を要しない。

根ごとに、零点の仮定なしで
$$
       \#P_m(B,C)\le m^{o(1)}\big(m^{7/8}+BCm/T(m)\big).                 \tag{1}
$$
より正確には第2項の代わりに $Cn/\min_{d}\lambda(d)$ を使える。
ここでの最小値は対象の導手のみで取る。

任意の固定 $0\le\rho<1$ と $k\le(\log X)^\rho$ に対して
$$
 \#\{m\le X:m\text{ odd},\ \omega(m)\le k,\ T(m)\le Y\}
                 \le Y X^{\rho+o(1)}\quad(1\le Y\le X).                 \tag{2}
$$
$k=(\log X)^{o(1)}$ なら右辺を $YX^{o(1)}$ にできる。
この上界を持つ上位集合は $T(m)$ の上限から生成できる。

したがって $X/2<m\le X$ で $\omega(m)\le k$, $B=X^\beta,C=X^\gamma$ とし、
$\beta,\gamma\ge0$, $0<\eta\le1/8$, $\beta+\gamma+\eta+\rho<1$ とする。
$T(m)\le X^{\beta+\gamma+\eta}$ のリストを除くと
$$
    \sum_{p\in P_m(B,C)}\log p \le X^{1-\eta+o(1)}.                     \tag{3}
$$
除いた根は $X^{\beta+\gamma+\eta+\rho+o(1)}$ 個以下である。
指数は全て固定とする。特に素因数の個数が有界なら任意の $\beta+\gamma<1$ に届く。
$B=\sqrt X$, $C=1$, $\eta=1/8$ では例外を $X^{5/8+o(1)}$ 個に限る。

[PR #1007 §7](https://github.com/porarrirr/yamamura-conjecture/blob/2ee3d3cd71fcf8a859dcefb2a858d1a2376d0500/research/strategies/compressed-fourier.md)
の $\beta<2^{1-k}$ は全ての根が対象である。ここでは根ごとに検査できる条件と引き換えに範囲を広げる。
[#1008](https://github.com/porarrirr/yamamura-conjecture/pull/1008) の境界での障害とも両立する。
リストは (3) の評価を適用する際に除いた根の上位集合であり、残余条件そのものを判定しない。

## 2. 正規化指数による生成と個数

奇素数 $r$, $r^a\parallel m$ について
$r^a\mid r^{2a-1}(r-1)=\lambda(r^{2a})\mid\lambda(m^2)$ なので $m\mid\lambda(m^2)$。
いま $T(m)=t$ と固定する。$m$ の異なる素数を小さい順に読む。
次の素数 $p$ より前の素数冪の積を $u$ とすれば、$p-1\mid tm$ で
$m/u$ の素因数は全て $p$ 以上だから
$$
                         p-1\mid tu.                                   \tag{4}
$$
従って $u=1$ から始め、$d\mid tu$ と $1\le a\le E=\lfloor\log_2 X\rfloor$ を取り、
$u(d+1)^a\le X$ ならその積を次の候補にする。各段で元の $u$ も残す。
$t=1,\ldots,\lfloor Y\rfloor$ の各々で $k$ 段後の和集合を取れば (2) の全根が含まれる。

実装では $p=d+1$ が奇素数かつ直前の素数より大きい場合に絞り、
$p^{a-1}\mid t$ を課してよい。これは $p^{2a-1}\mid tm$ から従う。
逆に、これらを各段で満たした積 $v$ は $T(v)\mid t$ を満たす。
実際 $p-1\mid tu$ と $p^{a-1}\mid t$ から $p^{2a-1}(p-1)\mid tv$。
全ての $p^a\parallel v$ について最小公倍数を取ればよい。
最後に $T(v)=t$ のときだけ出力する。こうすれば重複しない。

$0<\sigma<1$ とし、$w(v)=v^{-\sigma}$ ($v\ge1$), $w(0)=0$ とする。
$A=\max_{1\le z\le YX}\sum_{d\mid z}w(d)$ とすれば、各 $u$ の子の重みの和は
$EA w(u)$ 以下である。各段の全重みは元の候補も数えて高々 $1+EA$ 倍。
各根の重みは $X^{-\sigma}$ 以上だから、個数は
$$
                     Y X^\sigma(1+EA)^k                                \tag{5}
$$
以下である。これは枝を絞る前から成立する。
$z\le X^2$ なら $\omega(z)\ll\log X$ であり、相異なる素数を小さい順に $r_j$ と書けば
$$
 \log\sum_{d\mid z}d^{-\sigma}
 \le \sum_{r\mid z,\ r\text{ prime}}-\log(1-r^{-\sigma})
 \ll_\sigma \sum_{j\le\omega(z)}(j+1)^{-\sigma}
 \ll_\sigma (\log X)^{1-\sigma}.
$$
従って任意の固定 $\sigma>\rho$ で $k\log(1+EA)=o(\log X)$。
$\sigma$ を $\rho$ に近付けると (2) になる。$k=(\log X)^{o(1)}$ のときは
任意の固定 $\sigma>0$ を使える。この議論で根ごとに $X^{o(1)}$ 個の選択を
$k$ 回掛けてなお $X^{o(1)}$ とする必要はない。

## 3. 導手を固定した位数の計数

$D=n/d$ とする。法 $n$ から法 $d$ への単元の還元は全射である。
その核の位数は $K=\varphi(n)/\varphi(d)\le D$。
$\lambda(n)\mid K\lambda(d)$ だから
$$
 I(d)\le I(n)\le m/T(m),\qquad n/\lambda(d)\le Dm/T(m).                \tag{6}
$$
ここで $D$ が $K$ の倍数とは限らない。例えば $m=15,d=9$ では $D=25,K=20$ であり、
$\lambda(225)=60$ は $25\lambda(9)=150$ を割らない。
[PR #1000 §1](https://github.com/porarrirr/yamamura-conjecture/blob/82fdc71cd1057002413693d386417df299f28d44/research/strategies/upper-square-root-energy.md)
の位数条件を導手 $d$ のままで用いる。
$p\le n$, $p\nmid n$, $p\mid R_d$ なら、$p^e\le n<p^{e+1}$ として
$f=\operatorname{ord}_d(p)<j=\lfloor n/p^e\rfloor<p$。
実際 $L_n F_n$ の還元は非零定数と $(\sum_{i=1}^j X^i/i)^{p^e}$ の積。
原始 $d$ 乗根での消滅から、零根を除いた次数 $j-1$ の多項式に次数 $f$ の因子がある。
よって $pf\le n$ である。$p\mid n$ は別途 $\omega(m)$ 個以内である。

### 素数の積だけを使う上界

位数を $f$ と固定する。有限可換群には指数と同じ位数の元があり、それが生成する部分群の
各剰余類には $f$ 乗して 1 となる元が高々 $f$ 個ある。従って全体で高々 $If$ 個 ($I=I(d)$)。
$p\le n$ の上記の素数を $M$ 個とすると、$n/f$ までの整数と
$(n/f)^2$ までの二素数の積をそれぞれ数えて
$$
 M\le I(f+D),\qquad M(M+1)f\le 2I(f^2+nD).
$$
同じ素数を二度使うことを許し、順序を除くと一意分解から積は全て異なる。
$f^2<n$ だから $M\le 2ID$ または $M^3\le 8I^2 nD$。
一方 $p>n$, $pf\le Cn$ なら $(n,Cn/f]$ で各剰余を高々 $CD/f$ 回数えればよい。
実際 $n$ は $d$ の倍数で、各剰余の出現回数は $1+CD/f-D$ 以下である。
従ってこちらは高々 $ICD$ 個でよい。
位数と導手の選択は $\tau(\varphi(d)),\tau(n)\le m^{o(1)}$ 通りなので、
$\#P_m(B,C)\le m^{o(1)}(BC I(n)+(m^2 B I(n)^2)^{1/3})$。
以下では第1項と別の誤差を得る。

### 短い区間の分布を使う上界

#1007 §§2–4 の計数で、主項を実際の $\lambda(d)$ に応じて残す。
任意の $Z\ge1$ に対して
$$
 \#\{x\ge1:(x,d)=1,\ x\operatorname{ord}_d(x)\le Zn\}
 \le m^{o(1)}(Zn/\lambda(d)+m^{7/8}).                                  \tag{7}
$$
$d$ の各素因数 $r$ で $r^b\parallel d$ とし、$f_r=\operatorname{ord}_r(x)$,
$j_r=\min(b,v_r(x^{f_r}-1))$ とする。$x=1$ では $j_r=b$。
$B_r=r^{b-j_r}$, $B_0=\prod B_r$, $Q=d/B_0$, $H=\prod f_r$ と置く。
奇素数での付値の持ち上げより $F=\operatorname{ord}_d(x)=\operatorname{lcm}_r(f_r B_r)$。
この分類の個数は $\prod_{r\mid d} b\tau(r-1)=m^{o(1)}$ 以下。
実際 $\prod b\le\tau(d)$ で、任意の固定 $\epsilon>0$ について
$\prod\tau(r-1)\le C_\epsilon^{\omega(d)}d^\epsilon$,
$\omega(d)=O(\log m/\log\log m)$ を使える。

分類を一つ固定する。法 $Q$ で各 $r^{j_r}$ における $f_r$ 乗根からなる直積群 $U$ を取り、
この群に入る $x\le Zn/F$ を全て数える。$|U|=H$。
法 $d$ への全ての持ち上げは $F$ 乗して 1 になる。
実際 $x^{f_r}\equiv1\pmod{r^{j_r}}$ なら $x^{f_r B_r}\equiv1\pmod{r^b}$ である。
従って $HB_0\le I(d)F$。区間の長さからの主項は
$$
                  \frac{Zn H}{FQ}\le \frac{Zn I(d)}d\le \frac{Zn}{\lambda(d)}.
$$

誤差を確認する。各 $r^a\parallel m$ の局所和を、周波数 $h$ を法 $r^{j_r}$ に移して調べる。
中国剰余定理による単元倍は付値を変えない。$j_r\ge3$ なら $a\ge2$ で
絶対値は $r\le r^{a/2}$ 以下。$j_r\le2$ で周波数が非零なら絶対値は対数因子を除き $O(r^{7/8})$ 以下である。
これを示すため、局所部分群を $S$、加法的な差の表現数を $R_S(c)$、
$E_i(S)=\sum_c R_S(c)^i$ とする。法 $r$ の場合、単元周波数の和は $S$ の剰余類上で一定で、
四乗和から $|\widehat S(h)|^4\le r E_2(S)/|S|\le r^3$。
法 $r^2$ で $r\mid h$, $r^2\nmid h$ の場合も、$S$ の法 $r$ への射影が単射なので同じ。

法 $r^2$ の単元周波数では $S$ は全ての $(r-1)$ 乗根からなる群 $G$ に入る。
[Shkredov, Corollary 7](https://arxiv.org/pdf/1208.6124#page=5) より $E_3(G)\ll r^3\log r$。
ここで非零の $r$ 乗剰余の群と $G$ は一致する。
$E_{i+1}(S)=|S|\sum_{x\in S} R_S(x-1)^i$ は差を第2成分で割れば従う。
Cauchy–Schwarz と $S\subseteq G$ から
$$
 E_2(S)^2\le |S|^3 E_3(G)/|G|,\qquad
 |\widehat S(h)|^4\le r^2 E_2(S)/|S|\ll r^{7/2}\sqrt{\log r}.
$$
従ってこの場合の上界には $(\log r)^{1/8}$ も付ける。全局所定数と対数因子の積は $m^{o(1)}$。
局所周波数が零の成分では自明な上界 $r$ を用い、
$|\widehat U(h)|\le m^{7/8+o(1)}(h,Q)^{1/8}$ を得る。
区間の Fourier 展開で非零周波数 $1\le |h|\le Q/2$ の正規化係数は $O(1/|h|)$。
$$
 \sum_{1\le h\le Q/2}\frac{(h,Q)^{1/8}}h
 \le (1+\log Q)\sum_{v\mid Q}v^{-7/8}=m^{o(1)}
$$
なので (7) が従う。(6) と (7) を $Z=C$ で全導手に適用すれば (1) になる。

## 4. 平方類を調べる際の帰結と限界

(2) を二進区間で合計し $I(n)\le m/T(m)$ を使うと
$$
 \sum_{\substack{X/2<m\le X,\ m\text{ odd}\\ \omega(m)\le k}} I(m^2)
       \le X^{1+\rho+o(1)} .
$$
従って (1) の集合の対数和を同じ範囲で足すと
$X^{15/8+o(1)}+BC X^{1+\rho+o(1)}$ 以下である。
また $0<\rho<1$ なら $k=\lfloor(\log X)^\rho\rfloor$ を取ってよい。
$\omega(m)>k$ の整数は
$X(\sum_{p\le X}1/p)^k/k!\le X\exp(-c_\rho(\log X)^\rho\log\log X)$ 個以下。
最初の不等式は $k$ 個の相異なる素因数の積の倍数を数え、次は素数逆数和と階乗の評価を用いた。
これを加えれば (3) には素因数個数を制限しない版もある。

平方類の主張に限り RH と原始二次 Dirichlet 指標に対する GRH を仮定する。
[第1帯域の下界 #982 §5](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md)
によれば、任意の非平方な導手部分積 $V$ に対し $v_p(V)$ が奇数となる素数の対数和は $\gg m$。
各 $R_d$ は法 2 の単項式還元と複素共役対から正である。
$n/2<p<n$ で各 $R_d$ は平方単元なので、$V$ の平方自由部分に対応する非主二次指標は
この全区間で 1 になる。台が $(1/2,1)$ の非負で非零な固定平滑関数を使うと、
明示公式による重み付き和の上界は $O(\sqrt n\log(4\operatorname{sf}(V)))$、
素数冪で指数 2 以上の部分は $O(\sqrt n\log^2 n)$、主指標での主項は $\gg n$。
これが上の下界を与える。

(3) のリスト外では、対象導手の部分積が非平方なら、次を同時に満たす奇付値の素数だけで
対数和 $\gg m$ が残る。
$$
                 p>n,\qquad p\operatorname{ord}_d(p)> Cn
                 \quad\text{（対象の全ての }d\text{）}.
$$
すなわち、これらの行への制限は対象導手が張る平方類上で単射になる。
全導手積が平方なら、非平方な対象部分積の補積はこれらの行を全て共有する必要がある。
一つの素数で相殺が起きないことまでは導けない。全ての対象導手が個別に平方の場合も残る。
特に (2) は残余集合の小ささだけからその集合と例外リストが交わらないことを保証しない。
固定目標と採用経路は変更しない。

## 5. 検証範囲

Lean と Mathlib は 4.36.0。Lean での証明は §2 の整数性、探索の網羅性、一般の非負な重みに対する
(5) の形の不等式、§7 の整除条件と有界性の同値、(9) および $m>903$ での下界を扱う。重みの特殊化と漸近評価、§3 の終結式と Fourier 評価、
§4 の解析的な帰結は紙上の候補である。

CPython 3.12.16 で $1\le m\le200000$ の全奇数を直接調べ、
$T(m)\le120$, $\omega(m)\le5$ で枝を絞った復元と比較した。14,801 回の訪問で得た 4,091 個が一致した。
別に $X=300,Y=12,k=4$ で枝を絞る前の各段の重みを有理数 $1/u$ で照合した。候補 158 個のうち条件を満たすのは 32 個。
次数以下の位数による個数上界、次数超で $C=2,7$ の個数上界は
$3\le m\le51$ の全奇数から全ての $1<d\mid m^2$ を取って検算した。\n非空の位数別の組が 410 個、重複を許す順序なしの素数対が 89,844 組、\n次数超の整数は 79,965 件（導手、根、$C$ ごとの延べ数）。
位数条件の試験であり、残余根の除外数には含めない。

~~~sh
lake exe cache get
lake build Yamamura.Research.CarmichaelExceptionList Yamamura.Research.CarmichaelClosure
python3 Yamamura/Research/check_carmichael_exception_list.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/carmichael.json
~~~

## 6. 根の大きさを制限しない有限検査

[残余条件の検査](../../Yamamura/Research/check_carmichael_residual.py) は次の問いを調べる。
奇数 $m\ge3$ で、下表の同じ行の $T(m)$ と $\omega(m)$ の条件をともに満たすとき、
[OddSquare.Residual](../../Yamamura/Research/OddSquareReduction.lean) を満たす根があるか。
実行結果は 0 個。根ごとの判定と枝を絞った列挙は Python であり、表全体の Lean 証明はない。

| $T(m)$ | $\omega(m)$ の上限 | 根の数 | 既知の初期区間 | 第3四分区間の外 | 第2帯域で除外 | $m\ge2^{64}$ （内数） |
|---|---:|---:|---:|---:|---:|---:|
| 2 | なし | 3 | 3 | 0 | 0 | 0 |
| 4 | 7 | 55,683 | 158 | 43,208 | 12,317 | 12,679 |
| 6–10 | 6 | 9,340 | 153 | 7,108 | 2,079 | 709 |
| 12–24 | 5 | 27,789 | 1,549 | 20,297 | 5,943 | 540 |
| 26–96 | 4 | 27,627 | 4,970 | 17,554 | 5,103 | 76 |
| 計 | | 120,442 | 6,833 | 88,167 | 25,442 | 14,004 |

$m>1$ の素因数 $p$ に対して偶数 $p-1$ は $T(m)m$ を割るから $T(m)$ は偶数。
$t$ を固定して (4) から $p$ を各枝で昇順に付け足す。
指数は $1\le a\le1+v_p(t)$ を全て試す。深さを固定すれば各段の分岐は有限である。
$t=2$ だけは深さの上限を使わない。最初は 3、次は 7、次は 43 のみ選べる。
$2\cdot903=1806$ の偶約数に 1 を足すと $3,7,15,43,87,259,603,1807$ で、
43 より大きい素数はない。従ってこの場合の全根は $3,21,903$。

試し割りで判定できない $p$ では、既知の $tu$ の素因数で $p-1$ を完全に分解する。
各素数 $r\mid p-1$ に対し $a^{p-1}\equiv1\bmod p$ かつ
$\gcd(a^{(p-1)/r}-1,p)=1$ となる $a$ を探す。$a$ は $r$ によって異なってよい。
任意の素因数 $\ell\mid p$ について、法 $\ell$ での各 $a$ の位数から
$r^{v_r(p-1)}\mid\ell-1$ が従う。全ての $r$ で成立すれば $p-1\mid\ell-1$ なので $p$ は素数。
合成数を示す失敗または因子が得られず、証人探索が打ち切りに達した場合はプログラムを異常終了させる。

各根を次の順で検査した。

1. $m<1284239$ なら既存の `symmetric_prefix` を使える。
2. 残りで $n=m^2$ の上位 3 ビットが 110 と異なれば `outside` を使える。
3. それ以外は $5\le p\le10000$ の素数で、ある $e\ge1$ に対して $2p^e\le n<3p^e$、
   $(3(2^n+1))^{(p-1)/2}\equiv-1\bmod p$ となるものを求める。
   さらに $n$ の $p$ 進表記の先頭桁を調べ、$2$ の指数を $p-1$ で簡約した上で
   平方剰余を直接列挙して [Detects](../../Yamamura/Research/OddSquareCriterion.lean) の条件を再確認する。

使った最大の証人素数は $p=2069$（$m=682078787883$）。
第2帯域による 25,442 件のうち 3,139 件は $m\ge2^{64}$。
これらの $(m,p)$ が与える $m p^a$（任意の $a\ge0$）にも既存の `Detects.tower` を適用できる。
表は $mp^a$ の追加分を数えない。表外の残余根の有無と (3) の例外全体の排除は未解決である。

~~~sh
python3 Yamamura/Research/check_carmichael_residual.py
~~~

CPython 3.12.16、標準ライブラリのみ。平方剰余の再検査を含めて 6.64 秒、最大 RSS 23,520 KiB。

## 7. 素因数の個数と根の大きさを同時に外せる条件

[有界性の証明](../../Yamamura/Research/CarmichaelClosure.lean)。
正整数 $t$ に対して
$$
 S_t=\{m\ge1:m\ \text{odd},\ \lambda(m^2)\mid tm\}
    =\{m\ge1:m\ \text{odd},\ T(m)\mid t\}
$$
と置く。ここでは $T(m)$ の**整除**を課す。$T(m)\le Y$ の列挙なら $1\le t\le Y$ の和集合を取る。

**判定条件。** $S_t$ が有界であることと、次の条件を満たす正整数 $U$ が存在することは同値である。
$$
 \text{任意の奇素数 }p\text{ について}\quad
 p-1\mid tU\ \Longrightarrow\ p^{v_p(t)+1}\mid U .                    \tag{8}
$$
与えられた $U$ については $tU$ の約数しか調べない。
全ての $t$ でこのような $U$ が存在するかどうかは、この同値からは分からない。

**十分性。** $m\in S_t$ とする。$v_p(m)\le v_p(U)$ を小さい $p$ から順に示す。
$p\mid m$ なら $p-1\mid tm$ で、その素因数は全て $p$ 未満なので帰納法から $p-1\mid tU$。
また $a=v_p(m)$ として $p^{2a-1}\mid tm$ より $a\le v_p(t)+1$。従って (8) より $m\mid U$。

**必要性。** $1\in S_t$ なので、有界なら最大元 $U$ がある。もし $p-1\mid tU$ だが
$a=v_p(U)\le v_p(t)$ なら、$Up$ も $S_t$ に入る。実際、$p$ 以外の素数冪の条件は保たれる。
$p^{2a+1}$ と $p-1$ は互いに素でどちらも $tUp$ を割るため、その積も $tUp$ を割る。
よって $\lambda((Up)^2)\mid tUp$ となり最大性に反する。これで (8) が必要となる。
有界なら最大元が全ての元の最小公倍数でもある。しかも有界でない場合、どの元からでも
この一素数の乗算で次の元を作れる。従って $U$ を求められないだけでは非有界性は結論できない。

$t=2$ では §6 の約数計算が $U=903$ に対する (8) を与える。従って
$\lambda(m^2)\mid2m$ なら $m\mid903$。$m>1$ で $T(m)$ は正の偶数なので
$$
              m>903,\quad m\ \text{odd}\quad\Longrightarrow\quad
              \lambda(m^2)\ge4m .
$$
特に全ての残余根でこの不等式が必要である。

### 同じ U で無限個の倍率を扱う

$M=3\cdot7\cdot13\cdot43=11739$ とする。正整数 $v$ の全ての素因数が法 $M$ で 1 なら
$$
              m\ \text{odd},\quad \lambda(m^2)\mid2vm
                  \quad\Longrightarrow\quad m\mid903 .                 \tag{9}
$$
例えば $46957=4M+1$ は素数なので $v=46957^j$（$j\ge0$）を全て許す。
(9) の対象となる倍率は無限にあるが、適用できる根は有限個である。

実際 $t=2v,\ U=903$ とする。奇素数 $p$ が $p-1\mid tU$ を満たすとき
$p=2de+1$ と書ける。ここで $d\mid903,\ e\mid v$。従って $e\equiv1\bmod M$。
次の下段の数は $M$ と $2d+1$ をともに割るので $p$ も割る。

| $d$ | 1 | 3 | 7 | 21 | 43 | 129 | 301 | 903 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 共通の素因数 | 3 | 7 | 3 | 43 | 3 | 7 | 3 | 13 |

$p$ 自身がこの素因数と等しくなければならない。最後の列では $p\ge1807$ で不可能。
従って $p\in\{3,7,43\}$ であり、$p$ は $v$ を割らない。これで (8) が成立する。
特に $m>903$ なら $T(m)/2$ は法 11739 で 1 と異なる素因数を少なくとも一つ持つ。
$T(m)=4$ の場合はこの必要条件を満たすので、(9) では排除できない。

## 8. 64 ビットの範囲で素因数の個数制限を外す

[全列挙コード](../../Yamamura/Research/check_carmichael_u64.cpp)。
$3\le m<2^{64}$ の奇数で $T(m)\le4$ のものを全て調べた。この範囲では $T(m)$ は
正の偶数なので、これは $\lambda(m^2)\mid4m$ と同値である。全ての奇数を調べたわけではない。

$p^a\parallel m$ なら $p^{a-1}\mid4$ より $a=1$。従ってこの探索では $m$ は平方自由であり、
(4) で $t=4$ として既に選んだ積 $u$ に対する $4u$ の偶約数 $d$ から
$p=d+1$ が直前の素数より大きい素数の場合だけ $up$ に進む。
逆に、この手順で生成した $m$ は全素因数で $p(p-1)\mid4m$ を満たす。
各根は一意な昇順の経路を持つので、どの段でも $m>1$ をそのまま一度ずつ検査できる。

上限を $X=2^{64}-1$ とする。$d\ge\lfloor X/u\rfloor$ なら $u(d+1)>X$ で、
以後の段でもこの約数とその倍数は不要。残す約数は最初に $2,4$ の二つ、
$up$ に進むたびに従前の各 $d$ について $d,pd$ のうち次の上限未満のものとする。
$p(p-1)\le4up<2^{66}$ なので、$p\le2^{33}$。10 万までの素数の試し割りで
全ての素数判定を完了できる。上限との比較は乗算前に除算で行い、$m^2$ には符号なし 128 ビットを使う。
第2帯域は平方剰余の表と先頭桁で判定し、証人ごとに Euler の規準と冪の区間も再検査する。

| 範囲 | 根の数 | 既知の初期区間 | 第3四分区間の外 | 第2帯域で除外 | 未検出 |
|---|---:|---:|---:|---:|---:|
| $T(m)\le4$、$3\le m<2^{64}$ | 16,910,643 | 161 | 13,050,672 | 3,859,810 | 0 |
| 上記のうち $\omega(m)\ge8$ | 16,867,636 | 0 | 13,017,309 | 3,850,327 | 0 |

最大の根は $18446742541972689945$、使った最大の証人素数は 3187。
第2行は §6 と重ならない追加分であり、最小の根は $310465155$。
第1行の残り 43,007 個は §6 の最初の 2 行から $m\ge2^{64}$ を除いた数と一致する。
従って §6 と §8 の和集合は **16,988,078 個**。このうち第2帯域で除外したのは
$25442+3850327=3875769$ 個である。これは独立の整数計算であり、Lean の定理数や
全奇数の連続検証範囲には加算しない。

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror Yamamura/Research/check_carmichael_u64.cpp -o /tmp/check-roots
/tmp/check-roots
~~~

GCC 14.2.0、実行 8.83 秒、最大 RSS 9,600 KiB。
