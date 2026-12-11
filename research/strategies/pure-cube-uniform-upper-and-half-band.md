# A uniform nonsplit upper cutoff and fast half-band local squareclasses

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7595123639)), #79, #595, #596 and #597. Fixed target, result, graph, workflows, verifier and toolchain untouched. This removes the exponent progression from the nonsplit sector of #595, gives a sharp one-candidate reduction for the third-highest pure cube-power conductor, and distinguishes actual odd valuation cancellation from cancellation of the whole local squareclass.

## 1. The decimated harmonic rows have no common characteristic-zero zero

Set $K_b(X)=\sum_{k=1}^bX^{k-1}/k$. For $b\ge11$, two distinct primes $\ell$ lie in $(b/2,b]$ by the second Ramanujan prime; see [Sondow, Theorem 1 and Example 1](https://arxiv.org/pdf/0907.5232). At such an $\ell$, the only coefficient of negative valuation is at index $\ell-1$, with valuation $-1$. If $\ell=b$ the entire lower Newton polygon has one edge with coprime height and width, giving irreducibility. Otherwise, its two edges have lengths $\ell-1,b-\ell$ and each slope has reduced denominator equal to its length. By the factorization theorem for Newton polygons, a proper factor over $\mathbb Q$ must have degree $\ell-1$ or $b-\ell$. The sets for two distinct primes are disjoint: any crossover requires $\ell_1+\ell_2=b+1$, impossible for distinct integers greater than $b/2$. Thus $K_b$ is irreducible. The same two-prime argument applies for $b=8,9$. The Newton polygon degree argument is classical; compare [Filaseta et al., truncated binomial expansions](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-37/issue-2/On-the-Irreducibility-of-a-Truncated-Binomial-Expansion/10.1216/rmjm/1181068761.full).

For an odd $Q>1$, decompose
$
 K_b(X)=\sum_{r=1}^{Q} X^{r-1}P_r(X^Q),\qquad
 P_r(Y)=\sum_{\substack{1\le k\le b\\k\equiv r\bmod Q}}\frac{Y^{(k-r)/Q}}{k}.
$
If the $P_r$ have a nonconstant common factor $g$, then $g(X^Q)\mid K_b(X)$, impossible by irreducibility and the nonzero coefficients at both $X^0$ and $X^1$. With the Cauchy bound $2b\ge2Q+Q^2+1$, the only missing small case is $b=10,Q=3$. Its cleared rows 2 and 3 are $5Y^2+8Y+20$, $2Y^2+3Y+6$; multiplying them by $-2Y+17$ and $5Y-42$ respectively and adding gives 88. This proves row coprimality in all the cases needed below.

## 2. A growing interval of pure upper layers has no nonsplit odd support

Let $q$ be an odd prime, $n=Aq^E$ with $A$ odd and $q\nmid A$, and $0\le J<E$. Write $B_{q^{E-J}}=\operatorname{Res}(\Phi_{q^{E-J}}, LF_n)$ with $L=\operatorname{lcm}(1,\ldots,n)$. Consider an odd prime $p\le n$, $p\ne q$, with $p\equiv1\bmod q$ which divides this actual norm. Write $Q=q^i=\operatorname{ord}_{q^{E-J}}(p)$, $M=Aq^J$, and $b$ for the leading base-$p$ digit of $n$. Then $p=1+tq^{E-J-i}$, $t$ positive even. As in #79 and #595, a primitive harmonic root $\alpha$ has $Y=\alpha^Q\in\mathbb F_p$, relative power basis of length $Q$, and all $P_r(Y)=0$. The rectangular Cauchy matrices give $2b\ge 2Q+Q^2+1$. Meanwhile $bp\le n$ gives $2b<M Q$, so $Q+2<M$, $b<MQ/2$. Only the $Q>1$ sector is considered in the resultants below.

**Compress to just $q$ rows before bounding the resultant.** For $Q>1$, take only the indices $r=(Q/q)s$ for $1le sle q$. After multiplying these rows by $Q/q$, they are exactly the decimated harmonic rows for
$$
 b'=leftlfloor qb/Q
ight
floor
$$
with spacing $q$, not $Q$. All vanish at $Y$. They satisfy the small-case budget of §1: for $Q=q$ this is just the original budget; otherwise $Qge q^2ge 2q$, $2bge Q^2$ gives $bge qQ$, hence $b'ge q^2ge q+(q^2+1)/2$. In particular these $q$ rows have no common characteristic-zero root. The compression is useful because $b'<qM/2$ and their degrees are at most $b'/q<M/2$ even when $Q$ grows.

Clear the compressed rows by $Delta_{b'}=operatorname{lcm}(1,ldots,b')le 8^{b'}$, writing $F_s$ for the integer rows. The denominator bound follows by induction from $Delta_bmid {bchooselfloor b/2
floor}Delta_{lceil b/2
ceil}$ as in #593. For each complex root of $F_1$ some other row is nonzero. At most $(q-2)deg F_1<b'$ integers $c$ make $G=sum_{s=2}^q c^{s-2}F_s$ vanish at any root of $F_1$. Thus some $cin{0,ldots,b'}$ gives a nonzero integer $operatorname{Res}(F_1,G)$, divisible by $p$ in the presence of the common modular root. Since $|F_s|_1le 2^{4b'}le2^{2qM}$, $b'+1le M^2$ and $|G|_1le2^{4b'+2qM}le2^{4qM}$, the Sylvester row-norm bound gives
$$
 ple |operatorname{Res}(F_1,G)|le 2^{3qM^2}.
$$
Therefore the nonsplit case is impossible when
$$
 Ege 2J+lceillog_q A
ceil+3q(Aq^J)^2.
	ag{1}
$$
Indeed $Q<M$ implies $ile J+lceillog_q A
ceil$, so then $p>q^{E-J-i}ge 2^{3qM^2}$. The resultant bound has exponent quadratic in $Aq^J$, rather than cubic if all $Q$ uncompressed rows are used.

If $q-1$ is a power of two, every possible odd norm valuation at $p\ne q$ has $\operatorname{ord}_q(p)=1$, so this is a uniform cutoff of the nonsplit sector on $(1/2)\log_q E-O_{A,q}(1)$ of the highest pure layers. In the remaining split sector $i=0$, one must have $2t<M$; under (1), $p=1+tq^{E-J}$ lies at depth one and has $b=\lfloor M/t\rfloor$ (the fraction $M/t$ is not integral since $M$ is odd and $t$ even). Its harmonic root must have exact order $q^{E-J}$ in $\mathbb F_p$. No exponent progression is needed; however the linear-shaped primes are an actual remaining sector, not a bound that proves they are all absent.

## 3. Exact residual sector for the top three pure cube layers

Take $A=1,q=3,E$ even, $E\ge4$. On $J=0,1$, $Q+2<3^J$ is already impossible. For $J=2$, the tight Cauchy budgets give exactly $(i,t)=(0,2),(0,4),(1,2)$. For $(0,4)$ the prime would satisfy $p\equiv5\bmod 8$ in Band 2, and the sole harmonic root $-2$ is a nonsquare, hence not of odd order. For $(1,2)$ at $E=4$ the leading digit at 7 is 1; at $E=6$ the candidate 55 is composite. At $E\ge8$ the candidate $p=1+2\cdot3^{E-3}\ge487$ has $b=13$. Rows 2 and 3,
$40Y^3+55Y^2+88Y+220$ and $3Y^3+4Y^2+6Y+12$,
have the integral Bézout constant $340816=2^4\cdot7\cdot17\cdot179$, so cannot vanish together at this prime. Thus the only possible below-degree **odd** support in the top three layers is $p=1+2\cdot3^{E-2}$, and only in the third layer when the fixed cubic $3X^3+4X^2+6X+12$ has a root of order $3^{E-2}$ modulo $p$.

## 4. Half-band lift with logarithmic rather than linear prime size cost

Suppose $n=(2b+1)d,\ p=2d+1$ is prime, $d>b\ge1,\ p^2>n$, and $n$ is odd. Then $n=bp+d-b$ with $0<d-b<p$, so $p\nmid n$. For a rational nonidentity $n$-th root $r\bmod p$ with singular leading harmonic value, put $R$ for its unique lift as an $n$-th root modulo $p^2$. Its odd order divides $d$, so one can lift as a $d$-th root and choose $s$ with $s^2=r$.

Define 
$
 \Lambda(z)=\frac{1-z^p-(1-z)^p}{p}\bmod p
           =\sum_{k=1}^{p-1} z^k/k.
$
The binomial formula and ${p-1\choose k-1}\equiv(-1)^{k-1}\bmod p$ prove the equality. Pairing $s,-s$ gives $\sum_{k=1}^d r^k/k=\Lambda(s)+\Lambda(-s)$. Grouping the original sum into its full $p$-blocks now gives the exact lift
$
 pF_n(R)\equiv
 \sum_{j=1}^{b}R^{jp}/j
 +p\left(1+\left(\sum_{u=0}^{b-1}r^u\right)\Lambda(r)
 +r^b\left(\Lambda(s)+\Lambda(-s)-\sum_{k=d-b+1}^{d}r^k/k\right)\right)
 \pmod{p^2}.
$
This needs modular powers, a $b$-term tail and no loop up to $p$; it works for hundreds of digits.

If the harmonic gcd with $S_n=(X^n-1)/(X-1)$ is entirely split and every singular lift above is a nonzero multiple of $p$, put $T(X)=\prod(X-r)$ over the singular roots and $V=S_n/T$. The normalized product $\operatorname{Res}(S_n,pF_n)$ has valuation $\deg T$; its angular unit is the product of the divided lift values times $\operatorname{Res}(V,H_b)$ modulo $p$ (Frobenius does not change that residue). Evaluate the latter in degree $b$ by exchanging the resultant arguments. At a singular harmonic root $r$, $V(r)=n r^{n-1}/((r-1)T'(r))$. At the remaining harmonic roots reduce the geometric sum and invert $T$ in the residual polynomial algebra; retain all harmonic multiplicities, the leading coefficient and the sign. This is exact even if the nonsingular harmonic factors do not split. Cases with a nonsplit **singular** factor or a depth-two zero are reported separately by the checker. For odd square $n$, the discriminant squareclass is the normalized product squareclass (the removed factor $p^{n-1}$ and the discriminant prefactor $n$ are squares).

## 5. Controls, genuine cancellation, and verification

* Exact FLINT checking of the residual prime shape at even $4\le E\le1000$ finds 13 prime candidates and four with odd-order roots. The sets of order exponents are $\{15,16\}$ at $E=18$, the multiset $\{132,132\}$ at 134, $\{319\}$ at 322 and $\{779,782\}$ at 784.
* At $n=3^{18}$, $p=86093443$, two distinct conductors $3^{15},3^{16}$ have exact normalized depth one. Their two values divided by $p$, 67283065 and 33025450, are independently obtained by a dense finite-log C++ replay. At this prime the full valuation is even but its angular unit is nonsquare.
* **Actual strict-Q3 cancellation:** at $n=3^{784}$, the 374-digit prime $p=1+2\cdot3^{782}$ gives exact depth one in each of $3^{779}$ and $3^{782}$. They exhaust all singular roots. The *full* discriminant is a square in $\mathbb Q_p$: the two odd valuations cancel and its unit is square as well. This is not a counterexample to Yamamura’s conjecture. In fact the full discriminant at the same degree is nonsquare at the separate prime $113$, in Band 2 at depth 182. It rules out inferring a witness merely from the isolated top-layer odd valuation. The Lean file stores and checks the two exact order roots.
* Sweeping half-band shapes $p=1+2\cdot3^{E-J}$ with even $E\le1000$ in strict Q3 and $1\le J\le5$ gives 13 exact local classes and eight nonsquare cases. At $E=786,J=4$ the very **same 374-digit prime** as the canceled $E=784$ probe has normalized valuation one; at $E=902,J=5$ a 429-digit prime also has normalized valuation one. Thus both are actual full-discriminant odd-valuation witnesses. The two positive cases are not extrapolations from root support alone. Dense small-prime comparisons independently check the lift and angular code.

```sh
python3 -m pip install python-flint==0.9.0
g++ -std=c++17 -O3 Yamamura/Research/check_pure_cube_full_collision.cpp -o /tmp/pure-cube
python3 Yamamura/Research/check_pure_cube_uniform_upper.py --collision-binary /tmp/pure-cube
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The Lean file checks the Newton degree-set incompatibility, Cauchy and exponential integer budgets, small Bézout and nonsquare identities, and explicit roots/lift arithmetic; the Newton and Frobenius theorems, height bounds, and angular computations are prose and independent exact arithmetic, not a linked Lean endpoint. Remaining: force a different local witness at arbitrary prescribed degrees, rather than expecting the residual split prime to survive.



Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PureCubeUniformUpper` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (5,908 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.PureCubeUniformUpper` compiles under Lean 4.36 and is kernel-checked: disjoint proper degrees, the compressed Cauchy/digit budgets, the exponential cutoff conflict, short Bézout identities, exact root orders of the strict-Q3 collision, and the p=113 arithmetic. Registered as graph node `pure-cube-uniform-upper-input`. The Newton/Frobenius/half-band linkage and full angular computation remain unformalized.
