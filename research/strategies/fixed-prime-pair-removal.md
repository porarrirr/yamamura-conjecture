# 固定素数の二層で内部の対を除き、全相対位置を同時に検査する

[親 issue #1](https://github.com/porarrirr/yamamura-conjecture/issues/1) の探索段階の証明案。
[前稿 #866](https://github.com/porarrirr/yamamura-conjecture/blob/02b3fdbc9a6e4403a651b199ea996d4b084fe82d/research/strategies/fixed-prime-alignment.md)
の内部の重なりに関する仮定を外す。固定した $q$ の実際の係数から計算できる必要条件を与える。
最後に残る同時成立の排除は未証明である。

## 1. 設定と入力

$q\ge5$ は素数、$n=q^2$、$M$ は $n$ 以下最大の 2 冪とし、$3M/2<n<7M/4$ を扱う。
$F_n=1+\sum_{j=1}^n Z^j/j$、$L=\operatorname{lcm}(1,\ldots,n)$、$A=LF_n$、
$R=\operatorname{Res}(\Phi_q,A)$、$S=\operatorname{Res}(\Phi_{q^2},A)$、$W=RS$ とする。
$R,S$ は正で $2,3,q$ と互いに素。実際、2 と $q$ での還元は単項式、
3 では $3^e\le n<3^{e+1}$ として $Z^{3^e}$ または $Z^{3^e}(1-Z^{3^e})$ の定数倍である。

$q-1=Nh$、$N$ は 2 冪、$h$ は奇数、$K=N/2$ とする。$K_i=\mathbb Q(\zeta_{q^i})$、
$E\subset K_1$ は次数 $N$ の部分体、$\sigma$ はそのガロア群の生成元で、複素共役は $\sigma^K$。
$$
 a=N_{K_1/E}A(\zeta_q),\quad b=N_{K_2/E}A(\zeta_{q^2}),\quad
 \pi_0=N_{K_1/E}(1-\zeta_q).
$$
$\bar\pi_0/\pi_0=-\eta$ で $\eta$ は奇数位数の根。$\langle\eta\rangle$ 内で $\rho^2=\eta$ とし、
$\pi=\rho\pi_0$ とすれば $\bar\pi=-\pi$、$N_{E/\mathbb Q}\pi=q$。奇素点で二次指標は変わらない。

$2q$ と素な整イデアル $I$ の絶対ノルムを $\mathcal N I$ とし、
$$
 w(I)(i)=\sum_{P}v_P(I)\chi_P(\sigma^i\pi)\in\mathbb F_2,\qquad i\in\mathbb Z/N
$$
と書く。$\chi_P$ は剰余体で平方なら 0、非平方なら 1。$Tx(i)=x(i+1)$、
$\Omega$ を全成分 1 の列とすると $w(\sigma^{-j}I)=T^j w(I)$。
[積公式の計算 #805](https://github.com/porarrirr/yamamura-conjecture/blob/1bcf230427f27463f0dd3a8ba6f47e05c28eda00/research/strategies/odd-square-smith-reciprocity.md)
を奇次数ノルムで下ろした前稿 §2 を使う。
$$
 w((a))=e_1\Omega,\qquad w((b))=e_2\Omega,\qquad
 e_1+e_2=1,\qquad e_2=\left[\left(\frac{L/q^2}{q}\right)=-1\right]
 +\frac{L/M-1}{2}\frac{q-1}{2}\pmod 2. \tag{1}
$$

## 2. 偶数剰余次数の寄与を整数一つで精算する

**補題 1.** $I=(a),(b)$ のそれぞれで、イデアルの最大公約数 $C=I+\bar I$、
$c=\sqrt{\mathcal N C}$ と置く。$c$ は整数、$c^h\equiv\pm1\pmod q$ で、
$$
 \boxed{w(C)=\kappa(c)\Omega,\qquad
 (-1)^{\kappa(c)}=\operatorname{sgn}_q(c^h)\left(\frac{-1}{c}\right).} \tag{2}
$$
$\operatorname{sgn}_q$ は剰余 $1,-1$ をそのまま符号に戻す写像。
$I/C$ に残るのは完全分解素数だけで、共役な二場所のうち高々一方だけが残る。
$W$ の平方性は仮定しない。

**証明.** $P\mid p$ の剰余次数 $d$ は 2 冪。
[円分体の Frobenius](https://math.berkeley.edu/~apaulin/NumberTheoryNotes.pdf#page=37)
により $d$ は $p$ の法 $q$ での像を位数 $h$ の部分群で割ったときの位数である。
$d>1$ なら分解群は複素共役を含み、$P=\bar P$。
従ってその深さは全部 $C$ に入り、一段につき $c$ に $p^{d/2}$ が掛かる。
$(p^{d/2})^h\equiv-1\pmod q$。$x=\sigma^i\pi$ は剰余体で $x^{p^{d/2}}=-x$ なので
$$
 x^{(p^d-1)/2}=(-1)^{(p^{d/2}+1)/2}
 =-\left(\frac{-1}{p}\right)^{d/2}.
$$
$d=1$ なら $P,\bar P$ は異なり、深さの小さい方だけ対を取る。
一対につき $c$ に $p$ が掛かり、$p^h\equiv1\pmod q$、二つの指標の積は
$x\bar x=-x^2$ より $(-1/p)$。掛け合わせれば (2) が従う。□

特に偶数次数を捨てるだけでは符号が反転し得る。(2) は反対位置の完全分解素点も一緒に処理する。
[共役対の除去](https://github.com/porarrirr/yamamura-conjecture/blob/73109472fb20df124f7095da2394266e3b51cf7c/research/strategies/involution-stripped-actual-norm-cuts.md)
に対し、ここでは除いた部分の指標を保存する。

## 3. 残る内部の重なりを除く

$J=I/C$ から始める。$H_s$ を位数 $2^s$ の部分群とする。$s=2,\ldots,\log_2N$ の順で、
$\sigma^j\in H_s\setminus H_{s-1}$ の指数を $\pm j$ ごとに一つ選び、同じ更新前の $J$ で
$$
 G_j=J+\sigma^{-j}J,\qquad
 J\longleftarrow J\Big/\prod_j(G_j\,\sigma^jG_j). \tag{3}
$$
各段の直前には $H_{s-1}$ の各軌道内に正の深さの場所が高々一つである。
$H_s$ の一軌道はこのような二軌道からなる。両方に場所があれば、その間を移す指数は向きを除いて一意である。
完全分解なので作用は自由で、$s\ge2$ では $j\ne-j$。従って (3) は同じ場所を二度使わず、
二つの深さ $x,y$ を $(x-y)_+,(y-x)_+$ にする。これで帰納法が閉じる。
合計 $N/2-1$ 個の $G_j$ を使う。一つの $G_j$ に同一有理素数上の複数の場所が入り得る。

最終イデアルを $I_a,I_b$ とする。各有理素数の上に各層で高々一場所しかなく、
$$
 R=m_a^2 r,\quad S=m_b^2 s,\quad
 r=\mathcal N I_a,\quad s=\mathcal N I_b,\qquad m_x=c_x^*\prod_j\mathcal N G_{x,j},
$$
ただし $c_x^*$ は $(x)$ に補題 1 を適用した $c$、積は全段にわたる。
$U=w(I_a),V=w(I_b)$ はそれぞれ (1) の右辺に次の補正を加えて得られる。
$$
 \kappa(c_x^*)\Omega+\sum_j(1+T^{-j})w(G_{x,j}). \tag{4}
$$
$w(G)(i)$ は有限環 $\mathcal O_E/G$ 上の $\sigma^i\pi$ 倍という置換の符号ビットから計算できる。
実際、イデアルの組成列に沿い、各商の各ファイバー上で掛け算に加わる平行移動は奇数位数なので偶置換。
各商の大きさも奇数なので符号は各段の符号の積となる。剰余体上の掛け算の符号は乗法群の巡回性から二次指標に等しい。
この証明に使う素因数分解は実際の置換計算には不要である。大きい環での直接列挙の効率は主張しない。

## 4. 複数の相対位置の同時条件

各 $j\bmod N$ について
$$
 J_j=I_a+\sigma^j I_b,\qquad D_j=\mathcal N J_j,\qquad B_j=w(J_j).
$$
$D_j$ は互いに素で $D=\prod_jD_j=\gcd(r,s)$ である。
実際、共通素数ごとに残った二場所が一致する回転がただ一つあり、そのときだけ小さい方の深さで入る。
$\mathcal O_E/J_j\simeq\mathbb Z/D_j$ は完全分解と中国剰余定理による。
従って $B_j(i)$ は $\sigma^i\pi$ をこの環に写した値の Jacobi 記号のビットである。

**定理 2.** $W$ が平方なら、内部の重なりや方向数にかかわらず
$$
 \boxed{U=\sum_j B_j,\qquad V=\sum_j T^j B_j.} \tag{5}
$$
実際、各 $p$ で $v_p(r),v_p(s)$ の偶奇が同じなので、その最小値を引いた両方の深さが偶数である。
逆に第一式の差が非零なら $r/D$ に、第二式の差が非零なら $s/D$ に奇付値素数がある。
両商は互いに素なので、それは $W$ の奇付値素数である。式の成立から平方性は従わない。

### 全方向の下位ビットを固定したときの可解性

列を $\sum_i x(i)T^{-i}$ で
$\mathcal B=\mathbb F_2[T]/(T^N-1)=\mathbb F_2[t]/t^N$、$t=1+T$ に移す。
$\Omega=t^{N-1}$。次の量は $D_j$ と二次部分体の情報で計算できる。
$$
 \beta=\prod_{i=0}^{K-1}\sigma^i\pi,\qquad
 \delta_j=[D_j\equiv3\pmod4],\qquad
 (-1)^{u_j}=\left(\frac{\beta\bmod J_j}{D_j}\right).
$$
$\sigma\beta=-\beta$、$\beta^2=(-1)^Kq$。従って
$t^{K-1}B_j=(1+T+\cdots+T^{K-1})B_j$ の第 $i$ 成分は $u_j+i\delta_j$。
偶数位置の指示列は $t^{N-2}$ だから
$$
 B_j\equiv L_j:=\delta_j t^{K-1}+(\delta_j+u_j)t^K\pmod {t^{K+1}}. \tag{6}
$$

**定理 3.** $\mathcal J=\{j:D_j\text{ が非平方}\}$ とし、その外で $B_j=0$ とする。
(6) だけを固定し、残る係数を自由にしたときの (5) の可解条件は次の通り。

* 空集合なら $U=V=0$。
* 一方向 $a$ なら $V=T^a U$ かつ $U\equiv L_a\pmod{t^{K+1}}$。
* 二方向以上なら $a\in\mathcal J$ を任意に選び $g=\gcd(N,j-a\mid j\in\mathcal J)$、
  $U'=U+\sum_j L_j$、$V'=V+\sum_jT^jL_j$ として
$$
 \boxed{U'\equiv0\pmod {t^{K+1}},\qquad
 V'+T^aU'\equiv0\pmod {t^{\min(N,K+1+g)}}.} \tag{7}
$$

**証明.** $Z_j=B_j+L_j$ は $t^{K+1}\mathcal B$ 内を動く。
$V'+T^aU'=\sum_{j\in\mathcal J}(T^j+T^a)Z_j$。
$N$ が 2 冪なので $j\ne a$ の係数の $t$ 進次数は $\gcd(N,j-a)$ であり、その最小値は $g$。
最小値を実現する $b$ を選ぶと $(T^b+T^a)t^{K+1}\mathcal B=t^{K+1+g}\mathcal B$。
従って (7) があれば $Z_b$ 一つで第二の合同式の左辺を作り、$Z_a=U'+Z_b$ とすればよい。□

これは自由な係数についての必要十分条件である。実際の $B_j$ はすべて固定されているので、
(7) を通っても (5) で排除できる場合がある。

## 5. 二方向の四乗剰余条件と大きさの下限

以下 $U,V$ は互いに異なる定数列とする。例えば (4) の補正が両方とも同じ定数列であればよい。
$W$ が平方なら $|\mathcal J|\ge2$。ちょうど二方向 $a,b$ のとき、
$(1+T^{a-b})B_a=\Omega$、$B_b$ も同様なので、$g=\gcd(N,a-b)$ に対し
$$
 \nu_t(B_a)=\nu_t(B_b)=N-1-g.
$$
(6) により両方向で次の条件が必要になる。

| 相対位置 | $D_j\bmod 4$ | $u_j$ |
| --- | --- | --- |
| $g=K$ | 3 | 制約なし |
| $g<K,\ N=4$ | 1 | 1 |
| $g<K,\ N\ge8$ | 1 | 0 |

実際、最後の行では $g\le K/2$ かつ $K\ge4$ より $N-1-g\ge K+1$。
特に各方向の奇付値素数が一つなら、下二行の $u_j$ は $p\equiv1\pmod4$ で
$q^{(p-1)/4}\equiv(-1)^{u_j}\pmod p$ を課す。これは $\beta^2=q$ と Euler の規準から従う。

**法 8 の追加条件.** $d=q,q^2$、$z$ を原始 $d$ 乗根、$y=z^{M/4}$ とする。
2 進的に
$$
 MF_n(z)/y^4\equiv1+2(y^{-2}-y^2)+4(y^{-3}+y^{-1}+y)\pmod8.
$$
実際、指数 $M/4$ の倍数で区間に入るものは $1,2,3,4,5,6$ 倍だけである。
逆数対の積は $1+4(y^4+y^{-4}+y^3+y^{-3})$。全対で括弧を足すと $2\mu(d)$。
$L/M$ は奇数で $\varphi(d)$ は偶数なので $R\equiv S\equiv1\pmod8$。
平方仮定の下では $R/D,S/D$ が整数平方だから $D\equiv1\pmod8$。

**素数冪の制約.** $p\mid D$ なら完全分解により $f=\operatorname{ord}_q(p)$ は奇数で、
[$p\mid S$ に対する持ち上げの排除](https://github.com/porarrirr/yamamura-conjecture/blob/92d2487aa0143057103721261906a9cecda62b03/research/strategies/prime-square-teichmuller-parity-cut.md)
（前稿 §3 にも証明）により $\operatorname{ord}_{q^2}(p)=f$。
従って両層の $E$ へのノルムの各深さは $f$ の倍数で、対の除去と最小値でも保存される。ゆえに
$$
 p^f\mid D_j\quad(p\mid D_j),\qquad p^f=1+2k_p q^2,\quad k_p>0,\quad k_p\not\equiv1\pmod3.
$$
最後は $3\nmid W$ による。異なる素数なら $k_p$ も異なる。

**系 4.** 上の定数列の仮定で $W$ が平方なら
$$
 \boxed{D\ge
 \begin{cases}
 (6q^2+1)(22q^2+1)&N=2,4,\\
 (4q^2+1)(12q^2+1)&N\ge8.
 \end{cases}} \tag{8}
$$
$N=4$ でちょうど二方向が反対位置でなければ $(12q^2+1)(28q^2+1)$ に強まる。
$D\mid\gcd(R,S)$ なので各下限は元の最大公約数にも使える。

**証明.** 奇付値素数が三つ以上なら $(4q^2+1)^3$ で十分。二つなら各方向に一つで、
法 8 で各奇数は自分の逆元、$f$ は奇数なので $D\equiv1$ より $k_1\equiv k_2\pmod4$。
反対位置なら両方奇数で、小さい順に少なくとも $(3,11)$ または $(5,9)$。
前者の積の方が小さい。反対位置でなければ両方偶数で少なくとも $(2,6)$。

さらに $N=4$ の後者では $q\equiv5\pmod8$ で、表より四乗非剰余が必要になる。

* $k=2$ なら $m=p^f=4q^2+1$。$\alpha=(1+2q)/2$ は法 $p$ で $q$ の平方根。
  $f$ は奇数なので [Jacobi 記号の相互法則](https://crypto.stanford.edu/pbc/notes/numbertheory/quadrecip.html) から
  $$
  \left(\frac{\alpha}{p}\right)=
  \left(\frac{2}{m}\right)\left(\frac{1+2q}{m}\right)
  =-\left(\frac{2}{1+2q}\right)=1 .
  $$
  ここで $m\equiv2\pmod{1+2q}$、$1+2q\equiv3\pmod8$ を使った。
* $k=8$ なら $p^f=16q^2+1$、$p\equiv1\pmod8$。$4q$ は法 $p$ で位数 4。
  **この条件だけでは四乗剰余とは限らない**が、実際は $f$ が奇数なので $p\equiv1\pmod{16}$。
  よって $4q$ は四乗剰余であり、2 が平方なので 4 も四乗剰余。

どちらも矛盾する。残る偶数のうち同じ法 4 の類で小さい順に少なくとも $(6,14)$ となる。□

## 6. $q\equiv3\pmod4$ で内部の符号が反転する場合

この場合 $N=2$。$C$ は整数 $c$ が生成するイデアルである。実際、完全分解なら両方に同じ深さ、
非分解なら $p\mathcal O_E$ 自身が素イデアルである。従って $c$ は整数基底での係数の最大公約数。
$h=(q-1)/2$ より (2) の符号は $\left(\frac{q}{c}\right)$ に等しい。
$U=A_0\Omega,V=A_1\Omega$ と置くと $A_i=e_{i+1}+\kappa(c_i)$（$c_0=c_a^*,c_1=c_b^*$）。
二方向の列は $B_j=(u_j,u_j+\delta_j)$ なので、(5) は厳密に
$$
 \boxed{\delta_0=\delta_1=1+\kappa(c_0)+\kappa(c_1),\qquad
 u_0+u_1=A_0.} \tag{9}
$$
内部の反転が片側にあると両方向とも $1\bmod4$ が必要になる。

**系 5.** $W$ が平方で $A_0=A_1=1$ なら $D\ge24q^2+1$ が成立する。
さらに $3^e\le n<3^{e+1}$ で $n\ge2\cdot3^e$ かつ $q\equiv2\pmod3$ なら
$D\ge40q^2+1$。

**証明.** $u_0+u_1=1$ から奇付値素数がある。二つ以上なら $(4q^2+1)^2$ で十分。
一つなら $D\equiv1\pmod8$ より $p\equiv1\pmod8$、従って $4\mid k$。
その方向で $u_j=1$ だから $\beta^2=-q$ より $-q$ が四乗非剰余でなければならない。
$k=4$ は法 3 で排除され、$k=8$ では §5 の通り $q$ は四乗剰余で
$p\equiv1\pmod{16}$ より $-1$ も四乗剰余。ゆえに $k\ge12$。
追加条件があれば §1 の還元で $R\equiv\Phi_q(1)\equiv2\pmod3$、
従って $D\equiv2\pmod3$。唯一の奇付値素数で $p^f\equiv2\pmod3$ となり、
$4\mid k$ と $k\equiv2\pmod3$ により $k\ge20$。□

一般の $N$ でも、$U,V$ の少なくとも一方が非零、または上の法 3 の追加条件があれば、
平方仮定の下で $D\ge16q^2+1$ である。実際、奇付値素数が必要で、
一つしかなければ上と同じ法 8 と法 3 の議論で $4\mid k$、$k\ne4$ となる。
特に法 3 の追加条件は $U=V=0$ でも $D=1$ を排除する。

## 7. 検算、ガロア群への接続と残る問題

[検算コード](../../Yamamura/Research/check_pair_removal.py) は Python 3.14.5 の標準ライブラリのみを使う。
$N=2,4,8$ について、完全分解した一素数上の深さ $0,1,2$ の全 $3^N$ 通りで (3) と補正を、
二層の深さ $0,1$ の全 $4^N$ 通りで最小値と (5) を検査した。基底列一つで検査し、他は回転と線形性による。
全 $2^N$ 列で (6) の前提を満たすものを検査し、全 $2^N-1$ 個の非空な方向集合で
自由係数の像を列挙し (7) の解集合と一致することを確認した。

実際の $q=5$ では終結式の整数行列式で $\gcd(R,S)=1$。法 31 の下層の根は $2,4$、深さは各 1、
上層の深さは 0。$\sigma:\zeta_5\mapsto\zeta_5^2$ の順で除いた対の列は $1010$。
また $R\equiv126\cdot751\pmod{751^2}$、$S\equiv136\pmod{751}$ で直接にも非平方。
$q=7$ では $R\equiv96,S\equiv42\pmod{97}$ で $(RS)^{48}\equiv55^{48}\equiv-1\pmod{97}$。
従ってこの場合は 97 が非平方性の証人になる。
[同じ符号条件を満たす別のイデアル](../failures/fixed-prime-signs-only.md) との違いは実際の係数での消滅条件にある。

[Lean モジュール](../../Yamamura/Research/PairRemoval.lean) では一対の深さ・一意性、層間の最小値の偶奇、
二列の方程式の解の構成、法 8 からの $k$ の合同式、二候補の整数下限を検証した。
数体の議論、全段への帰納、列環での次数計算、四乗剰余条件、終結式の計算は紙上または Python での検証である。

```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 Yamamura/Research/check_pair_removal.py
lake env lean Yamamura/Research/PairRemoval.lean
python3 scripts/verify.py --report .lake/pair-removal.json
```

Lean/Mathlib 4.36.0。初回の検証成功時は 4196 ジョブ、46.97 秒、最大常駐 2,574,073,856 bytes。
研究モジュールは直接 6、推移的 2515 imports。研究モジュールと固定目標の kernel replay と監査が成功した。

前稿の恒等式
$$
 \operatorname{disc}(F_{q^2})=\left(\frac{q}{L^{(q^2-1)/2}}\right)^2 RS
$$
と [#796 の galois_iff_units](https://github.com/porarrirr/yamamura-conjecture/blob/4fafec407a57c49a87e9e27fb822d365e5db8242/Yamamura/Research/OddSquareReduction.lean)
により、上の必要条件を一つでも破れば $\operatorname{sf}(R)\ne\operatorname{sf}(S)$、
$\operatorname{Gal}(F_{q^2}/\mathbb Q)\simeq S_{q^2}$。
証明グラフの target は未解決のままである。

**残る第一の問題。** (5) を通るとき、互いに素な $r/D,s/D$ の少なくとも一方に奇付値があることを、
$A(\zeta_q)$ と $A(\zeta_{q^2})$ の同時の消滅条件から導く必要がある。
特に (9) で $A_0=A_1=0$、$D=1$ の場合には、除いた内部の符号だけで (1) が成立し得る。
これは符号計算だけでは解消しない。合成数 $m$ の全体への拡張もここでは主張しない。
