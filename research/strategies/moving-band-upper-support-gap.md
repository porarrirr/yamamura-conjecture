# Moving bands with no upper cyclotomic support

Refs #1 ([7593319428](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7593319428)), #75, #154, #414, #551, #556, #560, #570, #589. Base ``00c744462ecc6345bdaab4d24841d3acf07b9029``. The norm-one compound conditions and compact translation chains are prior. The new inputs are a mixed root-of-unity evaluation, its quantitative height combined with a lifting bound, the resulting moving support gap, and elimination of the order-one sector for $A=1,9$.

## 1. Actual upper support has a mixed Frobenius product

Let $n=Aq^E$ be odd, $q$ an odd prime prime to $A$, $E\ge1$, $L=\operatorname{lcm}(1,\ldots,n)$, and $B_d=\operatorname{Res}(\Phi_d,L F_n)$ for $d\mid n$. The upper packet means every $B_d$ with $q^E\mid d$. For a probe $p\le n,\ p\ne q$, write $p^e\le n<p^{e+1}$, $b=\lfloor n/p^e\rfloor<p$. The reduction of $L F_n$ is
$$
 (L/p^e)\sum_{j=1}^b X^{jp^e}/j .
$$
The scalar is a $p$-unit, and $b=1$ gives no support. If $p\mid B_d$, then at some prime above $p$ the harmonic value at a primitive $d$-th root reduces to zero. The root reduces to order $d'$, the prime-to-$p$ part of $d$: its $p$-primary component reduces to 1, and reduction is injective on prime-to-$p$ torsion. Its $p^e$-th power has the same order and is a root $\alpha$ of
$$
 P_b(X)=b\sum_{j=0}^{b-1}\frac{X^j}{j+1}.
$$
Let $F=\operatorname{ord}_{d'}(p)\le b-1$. If $h=\operatorname{ord}_q(p)>1$, then $q^E$ divides $(p^F-1)/(p-1)$, so
$$
 \eta=\prod_{j=0}^{F-1}\alpha^{p^j}\in \mathbb F_p^\times,\quad
 \eta^A=1,\quad s=\operatorname{ord}(\eta)\mid\gcd(A,p-1).
$$
This works even for $p\mid A$. For mixed conductors one cannot in general replace $\eta$ by 1.

## 2. Effective integer height

Let $C_b$ be the companion of $P_b$, $\Delta_b=\operatorname{lcm}(1,\ldots,b)$, $k=F$, and $c=\binom{b-2}{k-1}$. The compact determinant $J_{b,k}(Z)$ of #560 satisfies
$$
 J_{b,k}(Z)=\pm\Delta_b^c\det(\Lambda^k C_b-ZI).
$$
In the exterior basis indexed by $k$-subsets of $\{0,\ldots,b-2\}$, the nonterminal columns give the dual relations $v_{S+1}=Z v_S$. Eliminate these equations with pivots 1, leaving $c$ bottom coordinates (minimum zero). For each terminal equation replace the translated coordinates by powers of $Z$ times their bottom coordinates and clear the row by $\Delta_b$. This also explains the bound below without needing the full exterior matrix.

The $F$ distinct conjugates supply independent companion eigenvectors; their wedge has eigenvalue $\eta$. Thus $p\mid \operatorname{Res}_Z(\Phi_s,J_{b,F})$. This resultant is nonzero. Indeed all complex roots of $P_b$ have modulus strictly greater than 1. For $a_j=1/(j+1)$ when $j<b$, $a_b=0$, the identity
$(1-z)P_b(z)/b=1-\sum_{j=0}^{b-1}(a_j-a_{j+1})z^{j+1}$
has positive difference coefficients summing to 1. On the closed unit disk, equality of the sum to 1 forces $\operatorname{Re}z=1$ because the first coefficient is positive, hence $z=1$, not a root. Triangularizing the complex companion shows that its exterior eigenvalues are products of nonempty indexed subsets of these roots, including multiplicities. None lie on the unit circle.

For $|Z|=1$, each compact row has absolute row sum at most $\Delta_b(1+b^2)$: the direct term costs $\Delta_b$, the last companion column has absolute sum at most $b^2$ before clearing, and collecting entries cannot increase the bound. The inequality $\Delta_b\le 8^b$ follows from
$\Delta_b\mid {b\choose\lfloor b/2\rfloor}\Delta_{\lceil b/2\rceil}$:
the highest power of any prime between $\lceil b/2\rceil$ and $b$ adds only one prime factor and supplies at least one factor in the binomial by the factorial floor formula. Induct using $b+3\lceil b/2\rceil\le3b$ for $b\ge2$. Since $1+b^2\le4^b$, the determinant bound from the product of row norms gives
$$
 0<|\operatorname{Res}_Z(\Phi_s,J_{b,F})|
 \le 2^{5b\varphi(s)\binom{b-2}{F-1}} .\tag{1}
$$

## 3. A genuinely moving exclusion, including mixed packets

Write $\operatorname{ord}_{q^E}(p)=h q^i\mid F$, $0\le i<E$. The odd-prime lifting identity gives $q^{E-i}\mid p^h-1$, and the order $h$ modulo $q$ puts that entire divisor in $\Phi_h(p)$. The cyclotomic Möbius product gives $\Phi_h(p)<2p^{\varphi(h)}$ for $p\ge3$: after discarding numerator factors at most 1, bound the denominator product below by $1-\sum p^{-j}>1/2$ for the finite set of positive exponents. Using $q^i\le b-1$ and (1),
$$
 n<2A(b-1)\,2^{5b\varphi(h)\varphi(s)\binom{b-2}{F-1}} .\tag{2}
$$
For fixed $A$, put $T=\log_2\log_2 n$ and
$$
 B(n)=\left\lfloor T-2\log_2 T-\log_2(8A)\right\rfloor .
$$
For all sufficiently large $n$, (2) is impossible throughout $2\le b\le B(n)$, since its exponent is at most $5A b^2 2^{b-2}\le(5/32)\log_2 n$, and $\log_2(2Ab)=o(\log n)$. Thus the interval $n/(B(n)+1)<p\le n$ contains no upper support from the sector $h>1$, not merely no odd valuations. In fact the leading-digit conclusion also covers deep probes with $b\le B(n)$. The cutoff may be small at ordinary numerical sizes; the finite results in §5 do not rely on asymptotics. If $0<\delta\le1$ is fixed and $A\le(\log_2 n)^{1-\delta}$, the same bound excludes $h>1$ up to $b=\lfloor(\delta/2)T\rfloor$ for all sufficiently large $n$.

The common odd/odd prime case for $n=q^2$ permits a stronger bound for any **fixed order $f$**. By #560 it has two disjoint degree-$f$ norm-one orbits, $f\ge3$ odd, $2f<b-1$ and $e<\varphi(f)$. Their wedges give nullity at least two, so $p^2\mid J_{b,f}(1)$ by invertible row reduction modulo $p$ lifted locally. The single determinant has the same row bound and is nonzero; therefore
$$
 q^2<(b+1)p^e\le 2^{b+(5/2)b\,\varphi(f)\binom{b-2}{f-1}} .\tag{3}
$$
For fixed $f$ this rules out common primes of that order in a leading band range of size $\gg_f(\log n)^{1/f}$; the order-three case has cube-root logarithmic growth. This is separate from the finite exact extension below.

## 4. Order one and complete gaps for $A=1,9$

If $h=1$, then $p=1+tq^{E-i}$ with $t>0$, $q^i=\operatorname{ord}_{q^E}(p)\le F\le b-1$. Since $bp^e\le n$, we have $bt<Aq^i$ and $t<A$. When $q>B(n)$ and $b\le B(n)$, necessarily $i=0$; if also $q^E>A$, then $p^2>n$, $e=1$, and $2t<A$. The coefficient $t$ is even for odd $p$. Without $q>B(n)$ there are fewer than $A$ coefficients per layer $q^i<B(n)$.

* **$A=1$, any $E\ge1$.** Order one is impossible ($t<1$), and $p=q$ has digit 1 and no support. For all sufficiently large odd prime powers $q^E$, the prime interval $n/(B(n)+1)<p\le n$ is disjoint from the upper support of $B_{q^E}$.
* **$A=9,E=2,q>3$.** For large $q$, only $t=2,4$ can occur. $2q^2+1$ is divisible by 3. If $4q^2+1$ is prime, then $b=2$ and $p\equiv5\bmod 8$; the sole root of $P_2=X+2$ is the nonsquare $-2$. Every element of odd multiplicative order is a square, so none of the three upper conductors $q^2,3q^2,9q^2$ can contribute. The ramified $p=q$ is below the interval for large $q$. Thus the same prime interval is disjoint from the entire upper packet.
* At the exceptional location $p=q>9$ in $n=9q^2$, $b=9$ and the upper tame orders are $1,3,9$. Their exact cleared resultants are $7129$, $3109591=37\cdot229\cdot367$, and the prime $98481394090065580021$. These five root primes are exactly the possible ramified upper **support** for $q>9$. The three values replay by both integer resultants and multiplication matrices. No ramified odd parity is asserted.

## 4b. Every fixed cofactor has such a gap on a progression

For an arbitrary fixed odd $A$ and $E=2$, the same complete upper gap holds for a positive-density progression of prime roots. For each even $t$ with $2t<A$, construct a distinct odd prime $\ell_t$ and a nonzero residue $r_t\bmod\ell_t$ with $\ell_t\mid 1+t r_t^2$: take a positive $K$ divisible by $2At$ and all earlier $\ell_u$, choose a prime divisor of $1+tK^2>1$, and set $r_t=K\bmod\ell_t$. The divisor is neither 2 nor an earlier prime, and does not divide $K$. The CRT gives one reduced class $q\equiv r\bmod M=\prod\ell_t$. For large prime $q$ in this class every order-one candidate $1+tq^2$ has a proper divisor $\ell_t$. Section 3 already removes the $h>1$ sector. Choose $q$ large so that $p=q$ and the primes of $A$ are below $n/(B(n)+1)$.

The prime number theorem in fixed arithmetic progressions gives relative density $1/\varphi(M)$ among prime roots in each sufficiently large strict-Q3 block: for fixed $A$ the prime-root interval of a block has positive constant relative length. For $A=25$ one explicit choice is $q\equiv661795\pmod{1768767}$ with obstruction divisors $3,13,7,11,19,31$ for $t=2,4,6,8,10,12$ respectively. This is no assertion about all roots outside the progression. For $A$ an odd square these are degrees that are themselves odd squares.

## 5. Independent arithmetic and finite bands

* **Uniform Bands 18 and 19 for prime-square collisions.** The only possible common odd orders are 3,5,7. For 3 and 5, reconstruct the exact compact determinant and derivative by CRT under explicit row norm bounds, with one differentiated row at a time. Rough gcds after removing primes $\le b$ are $19^7,19^{27}$ for Band 18 and 1,1 for Band 19. Direct geometric-exponent gcds at 19 have insufficient degree. For order 7, the two disjoint orbits have a complement of degree 3 or 4 and required product $(-1)^{b-1}b$. Compute that compact determinant directly; check its removed small primes by the geometric-exponent gcd, then use the unfactored 3,521- and 18,753-bit moduli. A gcd of 1 with the order-seven compound at 1 excludes the entire residual prime support. Together with #560 and #570 this gives $p<q^2/20$ for a below-degree common odd/odd prime. The extra Band 20 result here is only order 3.
* **Mixed positive controls.** At $n=975^2,p=53$ and $n=28413^2,p=67$, exact harmonic roots have orders 117 and 539 and irreducible degrees 2 and 3. The exterior eigenvalues are respectively 49 and 15, of orders 13 and 11, while both order-one determinant tests are units. The second example has odd residue degree. These are positive support, not odd-parity certificates; the examples refute a mixed order-one-only filter.
* **Strict-Q3 finite window.** For $q>B,\ p>n/(B+1)$, $A=1,9$, $e=1$, and a singular upper root forces $\operatorname{ord}_{q^2}(p)=\operatorname{ord}_q(p)<B$. Exactly lift each appropriate reduced torsion class to $q^2$, testing both odd and even orders. Compare the degrees of the gcds of $P_b$ with $X^n-1$ and $X^{n/q}-1$; for the small roots $q\le B$, test all primes directly and recover the precise tame order by divisor subtraction (including ramification). At $q<10^7,B=40$, **all 278,520** eligible strict-Q3 degrees have no upper support for $n/41<p\le n$: 133,078 at $A=1$, 145,442 at $A=9$. The main shortlist has 103,391 prime rows, plus 2,087 direct small-root checks. A separate deeper run at $200<q<10^6,B=200$ excludes support for $n/201<p\le n$ at all 37,650 eligible degrees (27,999 prime rows). This does not bound support above $n$.

```sh
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 Yamamura/Research/check_moving_band_product_cuts.py --limit 10000000 --bands 40
python3 Yamamura/Research/check_moving_band_product_cuts.py --limit 1000000 --bands 200
python3 Yamamura/Research/check_moving_band_product_cuts.py --pair-bands
lake exe cache get
lake env lean Yamamura/Research/SplitPairProductCuts.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

Lean verifies the strict complex norm bound for the actual harmonic leading polynomial, the compact budget arithmetic, the complement and derivative implications, and the order-one Band-2 nonresidue arithmetic. The cyclotomic bridge, resultant height and cutoff applications are prose; the finite exclusions are exact executable arithmetic, not a linked Lean target. The forbidden window is *below degree*. The proof does not force a negative full row at an arbitrary input, or prevent low-prime and above-degree split cancellation. Next: use the gap to constrain parity combinations across these two remaining ranges.



Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.SplitPairProductCuts` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (5,908 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.SplitPairProductCuts` compiles under Lean 4.36 and is kernel-checked: complement product carrying, chain steps, double-root evaluation, gcd cuts, and the geometric depth cut behind the moving-band support gap. Registered as graph node `split-pair-product-cuts-input`. Cyclotomic/resultant-height linkage and the asymptotic conclusions remain unformalized.
