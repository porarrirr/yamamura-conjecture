# One congruence class for all conductor products over growing cores

Paper argument for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) and the prime-root specialization [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870). No analytic hypothesis. This constructs families at every sufficiently large scale. It does **not** place an arbitrary prescribed prime in the constructed class.

## 1. Quantifiers

Fix $0<\epsilon,\delta<1$ and $32/37<\beta<1$, for instance $\beta=9/10$. Write $X=\log Y$, $L=\log X$, $H=\lfloor L^{1-\delta}\rfloor$, and use the family
$$
 \mathcal C=\{C\ge1:C\ \text{odd},\quad \varphi(C)\le(1-\epsilon)\log_2 X\}.
$$
Unsubscripted logarithms are natural. We use $Z$ for the polynomial variable. For every sufficiently large real $Y$, there is a **single reduced class** $u\bmod M$ with $\log M=o(\log Y)$ containing a prime $q\in(Y,Y+Y^\beta]$. Every such prime in the class works simultaneously for **all**
$$
             C\in\mathcal C,\qquad 1\le a\le H,\qquad n=Cq^{2a}.
$$
For each of these degrees taken separately the integers
$$
 R_d(n)=\operatorname{Res}(\Phi_d,L_n F_n),\quad
 d\mid n,\ d>1,\qquad
 L_n=\operatorname{lcm}(1,\ldots,n),\quad F_n=1+\sum_{i=1}^n Z^i/i
$$
are independent in $\mathbb Q^\times/\mathbb Q^{\times2}$. Thus every nonempty subproduct is nonsquare, including the full product. For square $C$ this gives an odd valuation of the actual discriminant by [the full-product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean). The choice $C=1$ includes the roots $q^a$.

**Every integer** $t\equiv u\bmod M$ in the same interval gives a nonsquare full product at all $Ct^{2a}$ above, including $C=1$. Such an integer exists within $M=Y^{o(1)}$ above $Y$. Here independence holds for the grouped columns described in §6. We do not assert the individual rank of all new conductors when $t$ is composite.

There is an additional version using just the old tests. For some positive integer $M_0$ with $\log M_0=o(\log Y)$, **every** integer $t\equiv1\bmod M_0$ in the same interval gives a nonsquare full product at every $Ct^{2a}$ above with $C$ a square greater than one. This version has the same subpower distance bound. In all versions we can prescribe a strict third-quarter block for a particular pair $(C,a)$ by taking $Y=((13/8)2^k/C)^{1/(2a)}$ for large $k$ with that pair eligible.

### Relation to previous constructions

* [#926](https://github.com/porarrirr/yamamura-conjecture/pull/926) separates small conductors at prescribed degrees. Its character rows may also see the complementary conductors. Here we construct multipliers that erase the entire complement on those rows, using the idea in [#323](https://github.com/porarrirr/yamamura-conjecture/pull/323) and [#763](https://github.com/porarrirr/yamamura-conjecture/pull/763). Factoring the leading harmonic polynomial bounds the log of the required period linearly in the leading digit.
* [#739](https://github.com/porarrirr/yamamura-conjecture/pull/739) and [#740](https://github.com/porarrirr/yamamura-conjecture/pull/740) prescribe signs on prime-power layers for fixed parameters in recurring windows. We use the inflated seeds of #740. Grouping core sizes and exponents lets a short list of rows work at many degrees. Making the testing primes grow successively avoids congruence conflicts with every earlier row.
* Unlike the fixed-core density conclusion in [#923](https://github.com/porarrirr/yamamura-conjecture/pull/923), both the allowed cores and exponents grow here. The guarantee on the chosen class is pointwise. Neither this construction nor an average over primes handles an arbitrary residual root.

## 2. Two tools

For $J\ge1$ let $H_J(Z)=\sum_{i=1}^J Z^i/i$. If a prime $p$ has $Jp^e\le n<(J+1)p^e$ with $e\ge1$ and $J<p$, then
$$
 L_nF_n\equiv(L_n/p^e)H_J(Z)^{p^e}\pmod p.
$$
Only multiples of $p^e$ survive. Reduction of the resultant uses a monic first argument. The scalar is a unit raised to the even degree $\varphi(d)$, and the Frobenius power fixes the resultant in the prime field. Thus for odd $p$
$$
 \chi_p(R_d(n))=\chi_p(\operatorname{Res}(\Phi_d,H_J)),
 \qquad \chi_p(R_d(n))=\chi_p(\Phi_d(-2))\quad(J=2)              \tag{1}
$$
with the second equality particular to $H_2=Z(Z+2)/2$. Here $\chi_p$ is the Legendre symbol, including zero. An even-degree scaling allows us to clear $H_J$ by a $p$-unit.

We use [Thorner–Zaman, Theorem 1.1 and (1.7)–(1.8)](https://arxiv.org/pdf/2108.10878) in the following form. For a fixed $\gamma>32/37$ and $x\to\infty$, every reduced class modulo $m=x^{o(1)}$ contains a prime in $(x-h,x]$ when $x^\gamma\le h\le x$. Indeed choose a fixed positive margin below $\gamma-32/37$ in (1.8). The main term is positive by (1.7) even in the exceptional case and the relative error tends to zero since $\log m=o(\log x)$. We apply this first to intervals of length $x^{1-o(1)}$ for the test primes, and finally with $32/37<\gamma<\beta$ for $q$. All estimates below are uniform over the finitely many data at each scale.

## 3. The old columns and their isolation

Put $C_*=\max\mathcal C$. We have $C_*\ll L^2$, since $\varphi(C)\ge\sqrt C$ for odd $C$ by multiplication over prime powers. Also $\max_{C\in\mathcal C}\tau(C)=L^{o(1)}$. Indeed for each fixed $\nu>0$, $b+1\le r^{\nu b}$ for every $b\ge1$ at sufficiently large primes $r$, and the finitely many smaller primes cost a fixed factor in $\tau(C)\ll_\nu C^\nu$.

For each $C>1$, each $a$ and each $d>1$ dividing $C$, apply the adjacent-digit construction of #926, §2. It gives an integer polynomial $G$ clearing $H_J$, and a prime $r$, such that, writing $B_b=\operatorname{Res}(\Phi_b,G)$,
$$
 v_r(B_d)\text{ is odd},\qquad r\nmid B_b\quad (1<b<d,\ b\text{ odd}),\qquad
 J\ll 2^{\varphi(d)/2}\le X^{(1-\epsilon)/2}\cdot O(1).          \tag{2}
$$
For clarity, the construction uses $G=2H_2$ for $d=3$ (take $r=3$), or when a primitive divisor $r$ of $2^{2d}-1$ has odd depth in $\Phi_d(-2)$. For $d>3$ such a primitive divisor exists by Bang–Zsigmondy, with no parity assumption on its depth. If the depth is even, $r^2\mid\Phi_d(-2)$ and one of $J=2r,2r+1$ gives depth one after clearing by $L_{2r+1}$. Indeed $-2$ has order $d$ and is the only contact. At the lift of this simple root of $\Phi_d$ the two evaluations differ by a quantity of depth one. The digit bound follows from $\log|\Phi_d(-2)|=\varphi(d)\log2+O(1)$ by Möbius inversion. We used $\varphi(d)\le\varphi(C)$.

All $B_b$ for odd $1<b\le C$ are positive. For $J\ge2$, a unit-circle zero $z$ of $H_J$ would satisfy
$$
 1=\sum_{i=1}^{J-1}\frac{z^i}{i(i+1)}+\frac{z^J}{J}.
$$
Equality in the triangle inequality gives $z=1$, impossible. Pair conjugate roots. The log of the product of these $B_b$ over odd $b$ is $O(J C^2)$ by $\log L_{J+1}=O(J)$ and evaluation on the unit circle. The same argument bounds the log of the positive integer $G(1)$ by $O(J)$.

Let $e=\lceil\sqrt X\rceil$. Choose a testing prime $p$ such that
$$
 J+1/4< C Y^{2a}/p^e <J+3/4.
$$
This is an interval of length $\asymp p/(eJ)$ with $\log p\asymp a\sqrt X$. Endpoint rounding can be avoided by using the middle half. The digit persists for $C t^{2a}$ throughout $Y<t\le Y+Y^\beta$, since the change in the ratio is $O(JH Y^{\beta-1})=o(1)$. Prescribe $p\equiv1\bmod8$, a nonresidue modulo $r$, and 1 modulo every other odd prime dividing a $B_b$ for $1<b\le d$ odd. The log modulus is $O(1+JC^2)=o(\log p)$, so §2 applies. The prime $p$ exceeds all the $B_b$ just bounded, $G(1)$, and the clearing indices, uniformly. By reciprocity the character on the old columns $b\mid C$, $b>1$, is positive at $b<d$ and negative at $d$. All old columns are units.

### Erasure with a short period

Factor $H_J(Z)/Z$ modulo $p$. If the distinct irreducible factors have degrees $f_i$, put
$$
          D_p=\operatorname{lcm}_i(p^{f_i}-1)< p^J .
$$
Indeed $\sum f_i\le J-1$. Every nonzero root $\alpha$ of $H_J$ satisfies $\alpha^{D_p}=1$ and none satisfies $\alpha^C=1$, by the old units including the check at 1. Define $M_0$ to be the lcm of 4, every $C$ used, and every $D_p$ of the old tests. Then
$$
       \log M_0 \ll X^{1-\epsilon/2} L^{O(1)}
           \le X^{1-\epsilon/3}                                      \tag{3}
$$
for large $Y$, since there are only $L^{O(1)}$ tests and $J\log p\ll X^{1-\epsilon/2}H$.

For $t\equiv1\bmod M_0$, the product of the **new** cyclotomics is
$$
          \frac{Z^{Ct^{2a}}-1}{Z^C-1}.
$$
This quotient evaluates to 1 at every root of $H_J$, including zero. Resultant symmetry and the even quotient degree show that the combined new product has positive character on this row. Thus the row for $d=C$ detects the full product whenever $C>1$. More generally, take the row for the largest selected old conductor. It detects that old subproduct even after adjoining the entire new product.

If $t=q$ is prime we get individual erasure. For $b\mid C$ including 1 and $j\ge1$,
$$
        \Phi_{b q^j}(Z)=\frac{\Phi_b(Z^{q^j})}{\Phi_b(Z^{q^{j-1}})} .
$$
Each quotient again evaluates to 1 at every root of $H_J$. This proves independence of the old columns modulo the span of **all individual** new columns, for every prime $q$ in the old class. To obtain full independence it remains to control subproducts entirely of new columns.

## 4. Auxiliary signs for the new columns

We spell out the growth estimates needed for the inflated seeds in [#740](https://github.com/porarrirr/yamamura-conjecture/pull/740). Fix one prime $L^3<s<2L^3$ with $s\equiv7\bmod8$ by the prime number theorem in fixed progressions. In particular $s>C_*$ and $\operatorname{ord}_s(2)$ is odd. For $1\le b\le C_*$ odd and $1\le k\le12H$ put
$$
       U_{b,k}=\Phi_{2b s^k}(2),\qquad
       V_{b,j}=\prod_{k=6(j-1)+1}^{6j} U_{b,k}\quad(1\le j\le2H).
$$
Every prime $\ell\mid U_{b,k}$ has $\operatorname{ord}_\ell(2)=2b s^k$. Indeed, if $\ell$ divides the index, the order would be its $\ell$-free part by reducing the cyclotomic polynomial modulo $\ell$. For $\ell\mid b$ that order would exceed $\ell-1$, and for $\ell=s$ it would be even. The prime 2 does not divide the value. Thus the $U_{b,k}$ have pairwise disjoint supports and all their prime factors exceed 3.

For completeness $U_{b,k}$ is nonsquare for $k\ge6$ uniformly here. With $b_0=\operatorname{rad}(b)$ write
$$
 U_{b,k}=P(x),\quad P=\Phi_{2b_0s},\quad x=2^{(b/b_0)s^{k-1}},
 \quad \deg P=2h\le 2s^2 .
$$
The next coefficient after the leading 1 is odd since the index is squarefree. Put $A_0$ equal to the sum of the absolute coefficients of $P$, so $A_0\le 2^{2h}$ by the unit roots. In the power series
$$
 (z^{2h}P(1/z))^{1/2}=\sum_{i\ge0} c_i z^i,\qquad c_0=1,
$$
the coefficients are dyadic with $v_2(c_i)=s_2(i)-2i$ for $i\ge1$, where $s_2$ counts binary ones. Indeed $\binom{1/2}{i}$ has that valuation by the factorial formula. Its contribution uses the odd linear coefficient to power $i$, and the earlier binomial coefficients have strictly larger valuation. Thus in $\sum_{i=0}^h c_i x^{h-i}$ every term except the constant is integral and the distance to an integer is at least $2^{-2h}$. On $|z|\le1/(2A_0)$ the analytic square root has absolute value at most 2. By Cauchy's bound the omitted tail after multiplication by $x^h$ is at most $4(2A_0)^{h+1}/x$, strictly less than $2^{-2h}$ since $\log_2 x\ge s^5$ and $h\le s^2$. This proves the claim.

Consequently every $V_{b,j}$ has a private odd-depth prime. The cost of prescribing arbitrary Legendre signs on all these $V$ is small because
$$
       \log\prod_{b,k} U_{b,k}
         \ll H C_*^2 s^{12H} = \exp(o(L))=X^{o(1)}.             \tag{4}
$$
The estimate follows directly from $U_{b,k}\le 3^{2bs^k}$ and $H\log s=o(L)$.

Now suppose a Band 2 prime $p$ is greater than $2^{C_*s^{12H}}+1$, and $q\equiv s^6\bmod(p-1)$ is prime. The cyclotomic quotient of §3 evaluated at $-2$ gives
$$
 \Phi_{bq^j}(-2)
 \equiv\frac{\Phi_b((-2)^{s^{6j}})}{\Phi_b((-2)^{s^{6(j-1)}})}
 = V_{b,j}\pmod p .
$$
The denominator and numerator are nonzero modulo $p$ since $p$ exceeds $2^{bs^{6j}}+1$. The equality uses $\Phi_b(-x)=\Phi_{2b}(x)$ for odd $b>1$ (for $b=1$ the minus signs cancel), then cyclotomic factorization with $s\nmid 2b$. Thus (1) reads off precisely the planned signs on new columns.

## 5. Sharing rows between degrees

One row is a test prime and its vector of signs, encoded by $+1\mapsto0$, $-1\mapsto1$. For any $C,a$, the new columns are the labels
$$
           (b,j)\quad (b\mid C,\ 1\le j\le 2a).
$$
There are at most $m=2H\max_{C\in\mathcal C}\tau(C)$ labels in any one degree. There is a binary matrix indexed by all possible labels as columns and
$$
            R=m+\lceil\log_2(1+|\mathcal C|H)\rceil
$$
rows which restricts to full rank on the labels of each degree. Indeed choose the columns independently and uniformly. Any specified nonempty subset sum vanishes with probability $2^{-R}$, and there are fewer than $|\mathcal C|H\cdot 2^m$ sums to check. A suitable matrix can also be found by finite search. This is a combinatorial existence argument, not a distribution assumption about the actual primes.

Group the pairs $(C,a)$ into boxes by splitting $\log C$ into intervals of length $1/100$ and $\log a$ into intervals of length $1/(200\log(3+C_*))$. There are $O((1+\log L)^3)$ boxes. For each nonempty box choose one member $(C_0,a_0)$ and put
$$
        \lambda=(\log(5/2)-\log C_0)/a_0 .
$$
For every pair in it we have $|\log C+a\lambda-\log(5/2)|<1/30$ by the mean value theorem. If a test prime satisfies
$$
             |2\log Y-e'\log p-\lambda|<1/(100H)              \tag{5}
$$
for some positive integer $e'$, then $2p^{a e'}<C q^{2a}<3p^{a e'}$ throughout the whole box and the entire interval for $q$. Indeed the logarithmic ratio differs from $\log(5/2)$ by at most $1/30+1/100+O(HY^{\beta-1})$. Use one copy of the binary matrix per box, assigning its signs to the $V_{b,j}$ of §4. In total we need only
$$
                N\le L^{1-\delta+o(1)}
$$
new test primes. This count is the reason that the successive congruence step below fits inside the available size.

## 6. Combining the congruences and choosing the prime

Start with $q\equiv1\bmod M_0$. Order the $N$ new tests arbitrarily. At step $i$ prescribe a test prime of logarithmic size
$$
              \Lambda_i=X^{1-\epsilon/4} L^i\qquad(1\le i\le N).
$$
Since $N\log L=o(L)$, $\Lambda_N=X^{1-\epsilon/4+o(1)}=o(X)$. For that test's box take $e'$ nearest to $(2\log Y-\lambda)/\Lambda_i$. It tends to infinity uniformly. The interval (5) then has $\log p=(1+o(1))\Lambda_i$ and length $\asymp p/(He')=p^{1-o(1)}$. In particular the size requirement in §4 is satisfied by (4)'s bound on $C_*s^{12H}$.

Let $M'$ be the modulus already imposed on $q$. Choose the following simultaneous conditions on $p$.

* Require $p\equiv3\bmod4$ and $p\not\equiv 0,1\bmod\ell$ for every odd prime $\ell\mid M's$.
* Prescribe one nonzero residue different from 1 at each prime dividing the $V_{b,j}$ so that their requested signs hold. With $p\bmod4$ fixed, quadratic reciprocity fixes how the prescribed residues determine each $(\ell/p)$. Both signs are available since these primes exceed 3. Use one private odd-depth prime per $V$ to set its sign after fixing all others.

These prescriptions are compatible even on shared moduli. Choose one class by CRT, using residue 2 at any unspecified odd prime of $M's$. Its log modulus is bounded by
$$
 O(1)+\log M_0+O\left(\sum_{l<i}\Lambda_l\right)
          +\log s + X^{o(1)} = o(\Lambda_i)
$$
by (3), (4) and geometric growth. The prime in (5) therefore exists by §2. Now $(p-1,M')=2$ and $(p-1,s)=1$. The new prescription $q\equiv s^6\bmod(p-1)$ is compatible with the previous odd class and yields a reduced class modulo $[M',p-1]$. This completes the induction.

The final modulus $M$ has $\log M\le\log M_0+O(\Lambda_N)=o(X)$. By §2 there is a prime in this class in $(Y,Y+Y^\beta]$. For every such prime, the old rows separate any subproduct containing an old column. If none occurs, the new matrix for its box separates it. This completes the proof.

### Arbitrary integers in the final class

Replace $q$ by any integer $t$ in that class and interval. We have $(C,t)=1$ since $C\mid M_0$ and $t\equiv1\bmod M_0$. Keep the old columns individually. For each new label $(b,j)$ use the resultant of $L_nF_n$ against the monic polynomial
$$
    \frac{\Phi_b(Z^{t^j})}{\Phi_b(Z^{t^{j-1}})}
      =\prod_{\substack{c\mid t^j\\c\nmid t^{j-1}}}\Phi_{bc}(Z).
$$
Indeed the order of a root whose $t^j$-th power has exact order $b$ is $bc$ with $c\mid t^j$, and all these roots are simple in characteristic zero. Hence each new conductor occurs exactly once among the groups. On the old tests the quotient evaluates to 1 as in §3. On the new tests its value at $-2$ is still $V_{b,j}$ since $t\equiv s^6\bmod(p-1)$. The Band 2 formula follows by multiplication over the even-degree factors. The same matrices prove independence of all $(2a+1)\tau(C)-1$ groups including the old columns, so in particular their full product is nonsquare.

The condition on $q$ remains essential here. At a prescribed degree the larger columns need not disappear on the old tests, and the residues of $q$ cannot be chosen independently. The next step toward the residual obligations would be to force separation without choosing the multiplier.

## 7. Exact control

Run from the repository root with Python 3.12.16, standard library only.

    python3 Yamamura/Research/check_core_uniform_transfer.py

For $q=920741$, $C=9$, $a=1$ we have $n=7629875901729$ in strict Q3. The old tests at 5 and 11 use $J=2$ and $q\equiv1\bmod(p-1)$. They are triangular on $3,9$ and positive on all six new columns. Six further Band 2 tests have $q\equiv s^6\bmod(p-1)$ for one explicitly verified prime $s\equiv7\bmod8$. They give rank six on the new columns. In the order $(3,9,q,3q,9q,q^2,3q^2,9q^2)$ the eight sign rows, low bit first, are $3,2,148,12,204,184,78,190$. They detect all 255 nonempty products, including two hits on the full product. The example verifies the polynomial signs and congruences directly. It is outside the residual set. It does not require the asymptotic size choices or certify their threshold.

Dropping the multiplier congruence can destroy separation even on an actual strict Q3 degree. For $q=9686363$, $n=9q^2=844430653509921$, $2\cdot 11^{14}<n<3\cdot 11^{14}$. The first two columns at 11 are positive and negative respectively, as before. But $q\equiv3\bmod10$ and the row is 250. Five of the six new signs are negative, so the full product is positive on this row. This control only exhibits local cancellation at 11.
