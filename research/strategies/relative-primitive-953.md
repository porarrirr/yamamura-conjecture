# A second fully split parity defect at 953²

Supplement to [#863](https://github.com/porarrirr/yamamura-conjecture/pull/863), using its actual complete scan at immutable head c348b3de64744156127ae75eff4cb8038a53f2db, the [isolated contact of #743](https://github.com/porarrirr/yamamura-conjecture/pull/743), and the real Hilbert product of [#861](https://github.com/porarrirr/yamamura-conjecture/pull/861). The primitive-projection method for absolute twists is prior work in [#812](https://github.com/porarrirr/yamamura-conjecture/pull/812). The new calculation uses a relative norm-one unit and eliminates **all** nonsplit odd residue sectors for one forced 953² upper defect.

**Result.** At the actual degree $n=953^2$ there exists a second rational prime $p\equiv1\bmod953^2$, necessarily $p>2,270,522,501$, with a nonconstant valuation-parity fibre in the real upper field over the real lower field. The prime is not located and need not have odd rational valuation. This strengthens the previously verified dichotomy of a very large split prime or residue degree $7,17,119$ for a further defect; it does not prove a pointwise rational norm-ratio theorem.

## Primitive projection

Write $B=F_n(z)F_n(z^{-1})$ in the real upper field and $m=q(q-1)/2$ for its Galois degree. Fix one relative norm-one circular unit $u$ as in #863, and run the Hilbert product formula for all its Galois conjugates, indexed by powers of a cyclic generator. At each rational prime $p$ let $W_p$ be the binary word of the local sign products across all real upper places above $p$, with factors weighted by their actual $v(B)$. Replacing $F_n$ by its cleared version does not change these parities, since the multiplier in $B$ is a rational square. Then $\sum_p W_p=0$. The dyadic signs are trivial by the paired mod-4 congruence and the fact these are units; the conductor prime is trivial by the monomial reduction. A prime with even order in the full complex cyclotomic group has even paired valuations (it is inert in the CM step), hence zero word.

At an odd-order residue class of degree $f>1$, residues of a quadratic character are invariant under the Frobenius subgroup, and every Galois element in the subgroup acts on each residue field as a Frobenius power. Consequently the word has period $m/f$; its polynomial is divisible by $\sum_{i=0}^{f-1}X^{im/f}$. For $q=953$, $m=453628=4\cdot113407$, with $113407=953\cdot119$. At a binary root $\xi$ of exact order $113407$, this geometric sum is zero for every possible nontrivial odd $f$ (including 7, 17 and 119). In fact $f\mid113407$, $\xi^{m/f}$ has exact order $f$, and $f>1$. This uses the full odd order $113407$ rather than just 953.

At the known $p_0=9082091$ the upper singleton of depth one makes its word a cyclic shift of the unit's unweighted residue word (choose Galois generator 3 and primitive root 1024). The exact calculation below gives
$$
 \gcd\!\left(D,\sum_{i=0}^{952}X^{476i}\right)=1
 \quad\text{in }\mathbf F_2[X].
$$
Since $\xi^{476}$ has exact order 953, this proves $W_{p_0}(\xi)\ne0$. Reciprocity then forces nonzero evaluation at a different $p$ with residue degree one in the complex upper field. A constant parity profile over every lower place gives trivial local signs for all relative norm-one units; thus this $p$ has the claimed nonconstant fibre. The earlier exact split scan excludes every such $p$ other than $p_0$ through $2500n+1$.

## Exact word and the aggregate kernel

With $z_j=1024^{3^j}$ and exponents taken modulo $n$ at $p_0$, the bit at index $j$ is the XOR of the two residue bits of $1-z_j^a$ and $1-z_j$. The centered root-of-unity factor is square and disappears. We use $a=429804\equiv1\bmod q$ in the finite-field word; if necessary add odd $n$ to make the centered representative odd. The word has weight 227140 and the actual contact is at index 403665 up to inversion. A second twist, $a=954$ with the same odd-representative convention, uses independent Euler residue tests and folds the four quarters modulo $X^{113407}-1$. Its unfolded and folded weights are 227296 and 56864, and the folded gcd with $\sum_{i=0}^{952}X^{119i}$ is also one. The two exact replays are independent of the original contact GCD, which was verified in #743/#863.

More generally, at an odd residue degree $f$ with no relative order jump use the quotient by Frobenius on the real group. Let its length be $m'$ and the number of relative fibres be $r'=m'/q$. The unit word $D$ is divisible by $X^{r'}-1$ since its coefficients sum to zero on each fibre by the norm-one law. Write $J=\sum_{i=0}^{q-1}X^{ir'}$. It is coprime to $X^{r'}-1$ because its reduction there is $q=1$ in $\mathbf F_2$. Therefore the kernel of **aggregate** conjugate measurements consists exactly of the fibrewise constants if and only if $\gcd(D,J)=1$. Indeed cyclic correlations are multiplication by $D$ after reversing the parity word in the quotient by $X^{m'}-1=(X^{r'}-1)J$. This argument works even with repeated factors. At the 953² seed the rank is 453152.

In contrast, the actual $q=5,p=251$ circular-unit word (generator 2, primitive root 64, index 21) is 1001010010 in ascending index order. Both individual fibre gcds with $\Phi_5$ are one, but the aggregate gcd with $J$ is $\Phi_5$. The **synthetic** parity subsets $\{4\}$ and $\{0,1,2,3\}$ then give identical aggregate measurements and opposite total parity; each word has weight less than $5/2$ in each fibre. This is not a harmonic contact claim at 25. It shows why the rank of ideal-by-ideal fibre observations should not be confused with the rank of the signs available after multiplying over a rational prime.

Replay with Python 3.12.16 / python-flint 0.9.0:

~~~sh
python3 Yamamura/Research/check_relative_primitive_953.py
~~~

The two word calculations, polynomial gcds, orders and the aggregate control are exact (4.72 s on the reference replay). This supplement adds no Lean declarations; the original #863 verifier result is unchanged. The first missing step remains a rational odd valuation or angular witness at every prescribed prime square.
