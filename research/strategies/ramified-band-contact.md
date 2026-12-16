# Exact shallow contact in the full conductor product

For [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871), put
$A_n=L_nF_n$, $L_n=\operatorname{lcm}(1,\ldots,n)$, and let $W_n$ be
the integer product of the nontrivial cyclotomic resultants in
**TruncatedLogConductorProduct.conductorProduct**.
Take a prime $p\ge5$ and $2p^e\le n<3p^e$, with
$(-2)^n=1\pmod p$. Write $n=p^a r$ with $p\nmid r$.
If $t=v_p(A_n(-2))>0$ and $a+t\le e$, then

$$
                         v_p(W_n)=t p^a .
$$

**RamifiedBandContact.exact_depth** proves this equation for the full
integer product in Lean. For an odd square degree and odd $t$ it gives
the symmetric Galois group. At depth one, $a+1\le e$ is automatic, even
if $p$ divides the square root. Indeed $p^e\mid n$ in this band would
force $n=2p^e$, which is even. The existence of such a witness
at each prescribed residual root remains open.

## Integer proof

Set $s=p^a$, $J=ts$ and $z=-2$. Put $u=z^{p^J}$, $w=u^s$.
Congruent integers $x,y\pmod p$ satisfy
$x^{p^b}\equiv y^{p^b}\pmod{p^{b+1}}$. Applying this at
$b=v_p(k)$ to $x^{k/p^b}$ and $y^{k/p^b}$ shows

$$
 (L_n/k)(x^k-y^k)\equiv0\pmod{p^{e+1}}
 \qquad(1\le k\le n).
$$

Thus $A_n(u)\equiv A_n(z)\pmod{p^{e+1}}$, and
$w^r\equiv1\pmod{p^{J+1}}$. In the binomial quotient by
$T=X^s-w$, the remainder of $A_n$ is constant $A_n(u)$ modulo
$p^{t+1}$. For $s\mid k$ this follows from $X^s=w=u^s$.
Otherwise $v_p(k)<a$ and the coefficient $L_n/k$ vanishes at this
precision. Divide the remainder by $p^t$. Its reduction is a nonzero
constant. Homogeneity of the resultant on the right gives valuation
$t\deg T=ts$.

Factor $X^n-w^r=TQ$. In the residue field, $Q(0)\ne0$ and
$Q(z)=r w^{r-1}\ne0$. The second-band form of $A_n$ has no roots
away from $0,z$, so $\operatorname{Res}(Q,A_n)$ is a unit.
Replacing $w^r$ by $1$ in the first polynomial preserves its
resultant modulo $p^{J+1}$. Finally
$\operatorname{Res}(X^n-1,A_n)=A_n(1)W_n$, with $A_n(1)$ a unit.

## The individual conductors

The integer argument also gives a layer-by-layer paper consequence. For
each $M\mid n$, keep the **same** second polynomial $A_n$ and set
$S_M=\operatorname{Res}(X^M-1,A_n)$. Put $d_0=\operatorname{ord}_p(-2)$
and write $M=p^b h$ with $p\nmid h$. If $d_0\nmid M$, the reductions of
the two polynomials are coprime. If $d_0\mid M$, use $s'=p^b$, $J'=t s'$,
$u'=(-2)^{p^{J'}}$ in the binomial argument. The bound $b+t\le e$ holds
because $b\le a$. The cofactor at the singular point now has value
$h (u'^{s'})^{h-1}$ modulo $p$, which is nonzero. It follows that

$$
 v_p(S_M)=
 \begin{cases}t p^b & d_0\mid M,\\ 0 & d_0\nmid M.\end{cases}
$$

Write $R_D=\operatorname{Res}(\Phi_D,A_n)$. Since
$S_M=\prod_{D\mid M}R_D$, these divisor sums uniquely determine the
valuations of all $R_D$ by induction on $M$. Setting $v_p(R_{d_0 p^j})
=t\varphi(p^j)$, including $j=0$, and setting the other valuations to
zero gives the prescribed sums since $\sum_{j=0}^b\varphi(p^j)=p^b$
and $p\nmid d_0$. This proves the conductor-wise formula on paper.
**depth_and_unit** formally checks the aggregate product at $M=n$.

## The residue after removing the exact power

Put $c=L_n/(2p^e)\bmod p$, $B=A_n(-2)/p^t\bmod p$ and $J=t p^a$.
The same integer factorization retains the residue of the quotient:

$$
      3c\,\frac{W_n}{p^J}
        = B c^{n-s}r(-2)^{2(r-1)} \pmod p .
$$

After division by $p^t$ the binomial remainder above reduces to $B$, so
its norm has residue $B^s=B$. The cofactor norm has residue
$c^{n-s}Q(0)Q(-2)$ by the two linear factors of the reduced harmonic
polynomial. Their two resultant signs cancel. Here
$Q(0)=(-2)^{r-1}$, $Q(-2)=r(-2)^{r-1}$ and $A_n(1)=3c\bmod p$.

For an odd square $n$, both $s$ and $r$ are squares, and $n-s$ is even.
Thus $W_n/p^J$ has the same square class in $\mathbb F_p^\times$ as
$3cB$. The formal theorem **symmetric_of_nonsquare_unit** gives
$\operatorname{Gal}(F_n/\mathbb Q)\cong S_n$ when this unit is a
nonresidue, including when $t$ is even. Equivalently, if $b$ is the
leading unit of $p^eF_n(-2)$, then $B=2cb$, so the test reads
$\left(\frac{6b}{p}\right)=-1$.

## A single seed for every positive height

Take $2p^E\le r<3p^E$, $p\nmid r$, $(-2)^r=1\pmod p$, and
$a\ge1$. The quotient $U=L_{p^ar}/(p^a L_r)$ is an integer prime to
$p$. All denominators not divisible by $p^a$ disappear modulo
$p^{E+1}$, as does the constant term of $A_{p^ar}$. Summing the
remaining terms and applying the evaluation congruence yields

$$
        A_{p^ar}(-2)\equiv U\big(A_r(-2)-L_r\big)\pmod{p^{E+1}} .
$$

Hence if $t=v_p(A_r(-2)-L_r)\le E$ with $t>0$, every positive
height has $v_p(W_{p^ar})=t p^a$. This is the checked theorem
**tower_depth**. For $p=11,r=25$ the constant-free seed is
$-23630974597488192\equiv11\pmod{121}$, giving
$v_{11}(W_{25\cdot11^a})=11^a$ for every $a\ge1$
(**eleven_tower**, including its seed calculation).

For a depth-three control take $r=1975^2$, $p=11$, $E=6$.
The first nonzero digit of $11^E(F_r(-2)-1)$ is 7 at depth 3.
The factor $L_r/11^E$ is a unit, so the finite computation and the
tower theorem imply $v_{11}(W_{11^ar})=3\cdot11^a$ for $a\ge1$.
At $a=6$ the square root $2\,628\,725$ lies in the third dyadic quarter
and also has an ordinary second-band witness at 313. The depth-three
seed check uses Python integer arithmetic outside Lean.

For the even-depth family, **even_depth_205_tower** proves in Lean that
$\operatorname{Gal}(F_{(205\cdot11^k)^2}/\mathbb Q)\cong S_{(205\cdot11^k)^2}$
for every $k\ge0$. For $n=(205\cdot11^k)^2$ the same denominator
filter applies with $J=11^{2k+2}$ and $\lfloor n/J\rfloor=347$.
The kept denominators are precisely $J,2J,\ldots,347J$ and the
constant term vanishes modulo $11^3$. The kernel checks just the
347-row seed and its LCM. Writing $S=L_{347}$, it gives
$A_{347}(-2)-S\equiv968=11^2\cdot8\bmod 11^3$ and
$S/(2\cdot11^2)\equiv5\bmod 11$. The unknown multiplier
$L_n/(J S)$ is a unit and occurs twice in the square-class test.
The short seed therefore gives the nonresidue $3\cdot5\cdot8\equiv10$
at every height. In the $11^e F_n$ normalization the divided digit
is 3, giving $6\cdot3\equiv7$. These represent the same square class
because $10\equiv5^2\cdot7\bmod11$. The full product valuation is
$2\cdot11^{2k}$; nonsquareness comes from its divided unit.
Compare the normalizations and 342-row tame certificate in
[#938](https://github.com/porarrirr/yamamura-conjecture/pull/938).

At degree $55^2=3025$ the checker also constructs the complete
multiplication matrix of $11^3 F_{3025}$ in each singular cyclotomic
quotient. The valuations at conductors 5, 55 and 605 are 1, 10 and
110, respectively. The five complementary resultants modulo 11 are
1, 5, 1, 1 and 1 in increasing conductor order. The divided unit of the
whole normalized product is 7, agreeing with the formula above. Multiplication by $L_{3025}/11^3$
does not affect these valuations. The three integer valuations add to
121 as in **eleven_tower**.

The checker compares the original $r$-term modular sum with the
shorter sum supported on multiples of $p^{E-t}$, and checks the first
nonzero digit at heights 1, 2 and 6. The degree-3025 matrix comparison uses SymPy.

~~~sh
python3 Yamamura/Research/check_ramified_band_contact.py
lake build Yamamura.Research.RamifiedBandContact
python3 scripts/verify.py
~~~

[Archived #134](https://github.com/porarrirr/yamamura-conjecture/pull/134)
and [#293](https://github.com/porarrirr/yamamura-conjecture/pull/293)
give earlier ramified transfer and tower arguments on paper.
[#801](https://github.com/porarrirr/yamamura-conjecture/pull/801) also
treats deeper strata and unit characters on paper.
[#309](https://github.com/porarrirr/yamamura-conjecture/pull/309)
formalized differences between individual split critical values.
[#921](https://github.com/porarrirr/yamamura-conjecture/pull/921) checked
the depth-one full product when $p\nmid n$ and classified the supporting
conductors. The result here directly connects arbitrary shallow depths
and ramification heights to the named integer product on the current main.
Depths greater than $e-a$ and pointwise prime selection still require
further arguments.
