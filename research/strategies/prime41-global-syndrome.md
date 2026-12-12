# A conductor-41 syndrome forces companions beyond an unequal-sign square site

Research for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7655593569). Uses the global cyclotomic-unit projection of [#821](https://github.com/porarrirr/yamamura-conjecture/pull/821) on the exact full-band orientation of [#822](https://github.com/porarrirr/yamamura-conjecture/pull/822). The local bits here are distinct from the two Hasse signs.

**Results.** For every actual strict-Q3 odd degree divisible by 41, with top three base-83 digits $(82,64,g)$ at $\nu\ge3$ and $g\ne8$, there is another split prime with odd ideal depth in conductor 41. No hypothesis on other packets at 83 is needed. At the strict-Q3 odd square $n=(41\cdot95941603)^2$, two specific companions are fully isolated across all packets and hence give genuine odd rational discriminant valuations. Even after accounting for both, the global syndrome forces another split odd ideal depth at a prime exceeding $10^8$. Isolation of that last contributor is unknown.

## Global equation and the pointwise seed

For $K=\mathbb Q(\zeta_{41})$, let $A=L_nF_n(\zeta_{41})$ and $U_a=(1-\zeta_{41}^a)/(1-\zeta_{41})$ for $a$ prime to 41. The latter is a unit. Use $S=(1,27,32,3)$ as representatives of the 2-part modulo inversion and $H=(1,10,18,16,37)$ as the cyclic odd part, respectively powers of $6^5$ and $6^8$ in the group of order 40. For a split prime $p$ define the coefficients at $h\in H$:
$$
 w_p(h)=
 \sum_{\substack{x\in\mathbb F_p,\ \operatorname{ord}(x)=41\\
                   v_p(L_n F_n([x]))\ \mathrm{odd}}}
 \sum_{s\in S}\operatorname{bit}_p\!\left(\frac{1-x^{s h}}{1-x}\right)
 \quad\text{in }\mathbb F_2 .
$$
Here $\operatorname{bit}_p$ is zero on squares and one on nonsquares, and $[x]$ is the Teichmüller lift. The five coefficients are read in the displayed order of $H$ in $R=\mathbb F_2[T]/(\Phi_5(T))$.

The sum of split words vanishes in $R$ by #821. At 2, the normalized second digits of $A$ and $U_a$ are inversion invariant in strict Q3, so dyadic Hilbert traces cancel in inverse pairs. Odd unramified unit bits are invariant under the residue Frobenius shift. A nontrivial odd shift kills the primitive component; a 2-part other than inversion groups the section sum into even orbits. If Frobenius contains inversion, $U_a$ differs by an odd-order monomial square from a unit in the index-two fixed subfield, so its character is zero. At the prime above 41, $U_{sh}$ reduces to $sh$, and the odd-order $h$ gives a constant word modulo the section; it vanishes modulo $\Phi_5$. There are no real places. Thus the result holds **without** a square determinant assumption.

The four conductor-41 roots at 83 are $9,75,37,31$, and at the stated digits their depths are $(2,1,1,2)$ by #822. This yields $w_{83}=T\ne0$ and forces another split prime with odd ideal depth, regardless of whether 83 is locally square or what other packets do there.

## Two isolated companions at the actual degree

Put $s_0=95941603$, prime by trial division. For $n=(41s_0)^2$:

| Prime | first two digits | unique contact root | leading angular unit | projected word |
|---:|---|---:|---:|---|
| 10169 | $1447,4$ | 931 | 8429 | $T^2$ |
| 1714621 | $3,119282$ | 1285398 | 351782 | $T+T^2+T^3+T^4$ |

Isolation is across the whole derivative, not just this packet. At both primes the residue degree of every $s_0$-divisible orbit exceeds the leading digit $b$: all candidate exponents $1,\dots,b$ of $p$ modulo $s_0$ are excluded. Even when the exponent of 41 in the degree grows, conductors divisible by $41^3$ also have residue degree greater than $b$, since $v_{41}(p-1)=1,2$ respectively. In the remaining sector the monic gcd of $S_b(X)=\sum_{j=1}^bX^j/j$ with $X^{41^2}-1$ is exactly $X-r$ at each prime, for the listed $r$.

At the split lifts $x=[r]$ and $P=p^\nu$, the exact grouping of the $p$-denominator blocks gives
$$
 PF_n(\eta)\equiv
 S_b(x)+p\left(\sum_{a=0}^{b-1}r^a\right)S_{p-1}(r)
        +p\,r^bS_t(r)\pmod{p^2}.
$$
The first nonzero normalized values are $10169\cdot8429$ and $1714621\cdot351782$. The normalized product over all stationary roots has valuation one at each prime. Since these primes do not divide $n$ and $\operatorname{disc}(F_n)=n\prod_{\eta\ne1}F_n(\eta)$ for odd square $n$, the **actual** discriminant valuation is $1-\nu(n-1)$, which is odd. The discriminant multiplied by $p^{\nu(n-1)}$ has valuation exactly one.

Both isolated witnesses coexist with the square $(-,+)$ site at 83 on infinitely many strict-Q3 degrees $n_e=(41^e s_0)^2$. The residue-degree exclusions above are uniform in $e$. At 83 all full-band harmonic roots have degree dividing 22, so higher 41-power and $s_0$-divisible orbits are excluded. The regular unit there depends on $n_e$ modulo $M=83(83^{22}-1)$, by #822, and $41$ divides $M$ just once. Take an arithmetic progression of exponents through 1 keeping this residue, and arbitrarily close logarithmic returns to its anchor in bases $2,83,10169,1714621$. The strict Q3 and leading digit inequalities are open at the anchor, so returns preserve all the indicated local calculations. This yields an unbounded family, not a uniform all-degree result.

## Residual word above the checked set

The exact scan exhausts all 143,974 rational primes $p\equiv1\bmod41$ up to $10^8$ for $n=(41s_0)^2$. For each, grouping the coefficients of $S_b$ by index modulo 41 reduces it to a polynomial of degree at most 40 on 41st roots. Evaluating at all 40 nontrivial roots gives **only** the three contact primes above. This is a finite completeness statement for one conductor and one degree, not a completeness claim for the whole collision set.

The accounted-for word is $T+T^2+(T+T^2+T^3+T^4)=T^3+T^4\ne0$ in $R$. Thus another completely split prime $p>10^8$ has odd ideal depth in conductor 41. Neither even residue degree, odd nonsplit places, nor ramification can absorb this word. The additional prime is unlocated and might still cancel in the full norm.

Run Yamamura/Research/check_prime41_syndrome.py with python-flint 0.9. Compile Yamamura/Research/scan_prime41_split_contacts.cpp with g++ -std=c++17 -O3 and run it. The complete output should be:

    p=83 b=82 roots 37 31 75 9
    p=10169 b=1447 roots 931
    p=1714621 b=3 roots 1285398
    primes=143974

Lean checks the three words, their residual and several residue values and modular order calculations. The reciprocity, recurrence and transfer to rational valuations are written proofs; the modular gcds and harmonic precision checks are executable.

**Open step:** for every prescribed strict-Q3 odd square, force a nonzero projected collision word or show that a forced companion is outside the simultaneous locally-square collision set. The present arithmetic does not prove that universal incompatibility.
