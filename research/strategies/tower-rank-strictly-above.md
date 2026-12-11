# Arbitrarily many odd valuation rows strictly above the degree

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7594367004)), #79, #89, #591 and #593. Independent of finite-block #594. Main base ``00c744462ecc6345bdaab4d24841d3acf07b9029``. We reuse the Cauchy bound of #79 and the private seed primes of #89. The new step is to remove **all below-degree odd support** from a prescribed block of upper pure conductors, by forcing the finite list of Teichmüller candidates to be composite on an exponent progression. This moves the actual rank above the degree, not just outside a fixed prime bank.

## 1. Pointwise below-degree cutoff for any prescribed number of top layers

Fix an odd prime $q$ with $q-1$ a power of two (including $q=3$), an odd positive $A$ prime to $q$ whose leading base-$q$ digit is 1, and a positive layer count $R$. At $n=Aq^E$, $E\ge R$, write $L=\operatorname{lcm}(1,\ldots,n)$ and $B_d=\operatorname{Res}(\Phi_d,LF_n)$. We only claim the following for the **pure** conductors $d=q^{E-J}$, $0\le J<R$, not for all divisors of mixed conductor. The norms are positive: conjugate roots pair, and on the unit circle the coefficient-difference identity for (1-z)F_n(z) forces z²=z³=1 at a zero (positive weights at both powers), then z=1, where F_n is positive.

At $p=q$ the leading digit is 1; the cleared polynomial reduces to a nonzero monomial and is a unit on every primitive $q$-power root. At $p=2$ the leading digit is likewise 1. For any other prime $p\le n$ with odd valuation in $B_{q^{E-J}}$, its tame residue degree $\operatorname{ord}_{q^{E-J}}(p)$ is odd by the norm valuation formula. Because $q-1$ is a power of two, $\operatorname{ord}_q(p)=1$; write
$
 \operatorname{ord}_{q^{E-J}}(p)=Q=q^i,\qquad
 p=1+tq^{E-J-i},\qquad t>0\ \text{even}.
$
The order statement implies the divisibility in this display even when $i=0$. This follows from the elementary odd-prime lifting formula (with $\operatorname{ord}_q(p)=1$); no lifting depth is assumed for $i=0$.

Let $b=\lfloor n/p^a\rfloor<p$ be the leading digit, with $p^a\le n<p^{a+1}$. The reduction $LF_n\bmod p$ is a unit times $H_b(X)^{p^a}$, $H_b=\sum_{j=1}^b X^j/j$. A primitive root $\alpha$ of order $q^{E-J}$ therefore satisfies $H_b(\alpha)=0$. The Cauchy bound of #79 applies independently of whether $A=1$, because it uses only $H_b$, the root order and $b<p$. For completeness put $y=\alpha^Q\in\mathbb F_p^\times$, write $b=Qk+s$, $0\le s<Q$, and group the coefficients in the basis $\alpha,\ldots,\alpha^Q$ over $\mathbb F_p$. The $Q-s$ short coefficient rows have length $k$, the $s$ long rows length $k+1$. Their coefficients $1/(r+jQ)$ give Cauchy matrices of full possible rank (all differences and denominators in the displayed ranges are nonzero mod $p$). All rows represent polynomials vanishing at $y$, a codimension-one condition. Hence $Q-s\le k-1$, $s\le k$, and
$
 b\ge Q+\frac{Q^2+1}{2}.
$
The bound $bp\le Aq^E$ now yields
$
 b t<Aq^J Q,\qquad Q+2<Aq^J,\qquad t<Aq^J.
\tag{1}
$
Indeed $t\ge2$ and $2b\ge 2Q+Q^2+1$. Consequently the set of possible triples $(J,i,t)$ is finite and **independent of $E$**. One can keep the exact tighter test $(Q+(Q^2+1)/2)t<Aq^JQ$ in this finite list.

Choose any even anchor exponent $E_*$ large enough that $E_*>J+i$ for all listed candidates. For each triple choose a prime divisor $\ell$ of $1+tq^{E_*-J-i}$; it is not $q$. If $E\equiv E_*\pmod{\operatorname{ord}_\ell(q)}$, the same $\ell$ divides the new candidate. For $E>E_*$ the candidate is strictly larger than $\ell$, so cannot be prime. Taking the lcm over the finite list gives an exponent progression on which **none of the top $R$ pure norms has odd support at any $p\le n$**. This is stronger than omitting an initial interval of bands. We do not assert that all below-degree valuations vanish; even contributions were not needed.

## 2. Arbitrary rank above the degree, with simultaneous strict-Q3 recurrence

**Claim.** For every such $q$ and each prescribed positive $R$, there is a fixed odd square $A$ prime to $q$, and a bounded-gap set of even exponents $E$, on which $n=Aq^E$ is in strict Q3 and the actual $R$ pure norm columns $B_{q^{E-J}}$, $0\le J<R$, restricted to primes **strictly larger than $n$**, have rank $R$ over $\mathbb F_2$. In particular there are at least $R$ distinct rational primes above $n$ supporting independent parity rows on those pure conductors. The choice of $A$ may depend on $R$; the theorem does not assert unbounded rank on a single $A$ fixed for all ranks.

To prove the claim, first choose a fixed even $E_0\ge R+2$. The seed integers
$
 C_J=\Phi_{q^{E_0-J}}(-2),\qquad 0\le J<R
$
have independent squareclasses even after quotienting by the rational classes of $2,q$: #89 supplies a private rational prime other than $q,2$, of odd valuation and distinct exact order in each seed. By quadratic reciprocity prescribe $R$ different reduced residue classes of probe primes, all $p\equiv -1\bmod q$ and $p\equiv1\bmod4$, with the $R$ respective character rows equal to the standard basis on the $C_J$. To see compatibility explicitly, assign the symbols at all nonprivate odd seed primes arbitrarily and at $q$ by the prescribed residue; adjust the symbol at each distinct private prime to give the requested row. CRT realizes the resulting conditions. The modulus is fixed at this stage and does not depend on the scale of the later degree.

Choose large $m$ for which $(3/2)q^{m+E_0}$ has dyadic phase in a fixed closed subinterval of strict Q3. Such $m$ exist arbitrarily far out, since $\log_2 q$ is irrational. Choose $A$ to be an odd square prime to $q$ near $(3/2)q^m$, so that it has leading base-$q$ digit 1 and $n_0=Aq^{E_0}$ is still strict Q3. This is possible with an arbitrarily small relative perturbation as $m\to\infty$, since square roots coprime to $2q$ have bounded gaps. By the prime number theorem in the prescribed fixed progressions there are distinct probes $p_i$ in $(0.40 n_0,0.41 n_0)$, hence all start in Band 2 at depth one.

At **any** Band-2 depth for $p_i$, the symbol of the actual $B_d$ equals the symbol of $\Phi_d(-2)$ whenever $p_i\nmid d$ and the latter is nonzero modulo $p_i$. Indeed $H_2(X)=X(X+2)/2$, Frobenius permutes primitive roots, their product is 1, and the scalar enters with the even exponent $\varphi(d)$. Here $p_i\ne q$; also $\operatorname{ord}_{p_i}(-2)\mid p_i-1$ is prime to $q$, so $q^E$ and $q^{E-J-1}$ in the geometric quotient are periodic modulo $\operatorname{ord}_{p_i}(-2)$. Take one even exponent period preserving all character rows.

The log phases $\log_2(Aq^E)\bmod1$ and $\log_{p_i}(Aq^E)\bmod1$ move by a fixed translation on a compact torus when $E$ increases by that period. The simultaneous band and strict-Q3 conditions are an open neighborhood of the anchor phase. Returns have bounded gaps on the progression: the forward multiples of a translation are dense in their compact subgroup closure (recurrences to 0 give the inverse translation in the closure), and the inverse images of the neighborhood under forward shifts cover this closure; take a finite subcover. This requires **no joint rational independence** of the log frequencies.

Choose a sufficiently large returning $E_*$ and apply the compositeness sieve of §1 at $E_*$. Refine the exponent period by all its new fixed divisor orders. The same compact recurrence applied starting at $E_*$ gives a bounded-gap set of later exponents retaining both the rows and the complete below-degree odd-support exclusion. Since each $B_d$ is positive (paired conjugates), its character is precisely its odd prime-parity evaluation. The selected probes are units in the norm factors and thus can be omitted from the prime support. The identity matrix of characters proves independence of the columns restricted to primes $>n$, as claimed.

## 3. An explicit pure-power degree with three independent rows above it

Take $q=3,A=1,R=3$ and $E_0=8$. From (1) the complete triples $(J,i,t)$ are $(2,0,2),(2,0,4),(2,1,2)$. Their values at $E_0$ are respectively 1459, 2917, 487. The order periods modulo these primes are 1458, 1458, 486. The probes 2213, 2237, 2273 have $-2$ orders 2212, 2236, 568, and the respective exponent periods for base 3 are 78, 42, 70. Their common even period, including the sieve, is 663390. The three character rows, with the top conductor as the least significant bit, are 1, 4, 7.

The following values satisfy the **strict** inequalities, independently checked with rational logarithm intervals:
$
 \begin{aligned}
 E&=29{,}090{,}978{,}288=8+663390\cdot43852,\\
 k&=46{,}108{,}109{,}695,\qquad (3/2)2^k<3^E<(7/4)2^k,\\
 (a_{2213},a_{2237},a_{2273})
   &=(4149477185,\ 4143674064,\ 4135114817),\\
 2p^{a_p}&<3^E<3p^{a_p}\quad(p=2213,2237,2273).
 \end{aligned}
$
Thus at $n=3^E$ the three top pure norms have rank three on actual primes **above $n$**. The Band-2 sign of the full discriminant is also negative at 2213 (and at 2273), using the geometric sum $S_n(-2)$; this is a separate full nonsquare certificate. We do not identify the three upper primes or assert that any of them is odd in the full discriminant after adding all lower conductors. At this explicit $E$, the period tests ensure no low odd parity can occur on the selected top factors. Further exponents in the same progression returning to the common band phases form a bounded-gap set with the same conclusions.

The checker encloses a logarithm after scaling its argument into $[1,2]$, using $2\sum_{j=0}^{N-1} z^{2j+1}/(2j+1)$ with $z=(x-1)/(x+1)$ and tail bounded by $2z^{2N+1}/((2N+1)(1-z^2))$. All sign, phase, period, primality and rank comparisons in the replay are exact; floating-point values are printed only after verification. No huge integer $3^E$ is constructed.

```sh
python3 Yamamura/Research/check_tower_rank_strictly_above.py
lake exe cache get
lake env lean Yamamura/Research/TowerRankStrictlyAbove.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The Lean module verifies the integer Cauchy-budget implications, proper-divisor transfer, compact finite-subcover step, power arithmetic, the explicit candidate list and all period and sign rows. The Cauchy/Frobenius bridge, fixed-progression prime distribution, phase verification and norm linkage are ordinary mathematical proof and exact executable arithmetic. The full all-degree target and cancellation of the remaining pure/mixed packets are open.



Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.TowerRankStrictlyAbove` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,258 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.TowerRankStrictlyAbove` compiles under Lean 4.36 and is kernel-checked: the row-count budget, proper-divisor forcing from the exponent period, compact finite cover, and explicit residues. Registered as graph node `tower-rank-strictly-above-input`. The Cauchy/Frobenius/cyclotomic bridge, prime distribution, and phase bounds remain unformalized.
