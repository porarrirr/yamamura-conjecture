# Frobenius inflation and families of hard-quarter witnesses

Refs #1 (target, exploration), #106, #124, #151, #202, #241, #246, #250,
and #227. This is a structured family of witnesses, not pointwise
selection for a prescribed square degree.

## Exact algebraic identity (Lean-checked)

Write $Q_n=1+X+\cdots+X^{n-1}$. Over a domain of characteristic $p$, for
$q=p^r$,
$$
Q_{nq}=(X-1)^{q-1}Q_n^q.
$$
Indeed, multiplying either side by $X-1$ gives
$(X^n-1)^q=X^{nq}-1$; cancel $X-1$.
For $n>0$, multiplicativity of the resultant gives
$$
\operatorname{Res}(h,Q_{nq}) =
 (-1)^{\deg(h)(q-1)}h(1)^{q-1}
 \operatorname{Res}(h,Q_n)^q .
$$
In $\mathbf F_p$ for odd $p$, this is **exactly the original residue**
if $h(1)\ne0$, since $q$ is odd and Frobenius fixes the prime field.
If $r>0$ and $h(1)=0$, the new residue is zero even if the old
one was nonsingular. All of these statements are checked in
`PrimePowerInflation.lean`; repeated roots of $h$ are permitted.

## Consequence for actual discriminants (mathematical argument)

Let $n>1$ be odd, $p^e\leq n<p^{e+1}$ with $e\geq 1$, and
$m=\lfloor n/p^e\rfloor$. Put
$$
H_m(X)=\sum_{i=1}^m X^{i-1}/i\in\mathbf F_p[X],\qquad
\rho=\operatorname{Res}(H_m,Q_n).
$$
Assume $H_m(1)\ne0$ and $\rho\ne0$. The residue of
$P_n=\operatorname{Res}(L_n F_n,Q_n)$ is $\rho$ times an explicit
nonzero square by the leading-band formula (#106/#202): the
denominator-clearing unit has exponent $n-1$, and the monomial
factor contributes $Q_n(0)=1$. For $n'=np^r$ the leading digit
is still $m$, the exponent is $e+r$, and $P_{n'}\bmod p$ is the
same $\rho$ times another nonzero square. Thus $P_{n'}/P_n$ is a
$p$-adic unit with square residue, hence square in $\mathbb Q_p$.
The exact discriminant–resultant identity (#124) gives the local class
$$
 [\Delta(F_{np^r})]=
 [\Delta(F_n)]\,[(-1)^{(p^r-1)/2}p^r].
$$
In particular, even inflation preserves the actual local square class.
The equality asserts nothing when a residue vanishes. For example,
$n=4489=67^2$, $p=11$, $e=3$, $m=3$ gives $\rho=8$ (nonsquare),
but $H_3(1)=0$ and inflation to $4489\cdot121$ gives zero.
The next section recovers the actual witness at the same prime.

## Recovering a witness when the leading residue vanishes (paper proof)

Retain the notation above, assume additionally $p\nmid n$, and allow
$H_m(1)=0$. Put $T=p^e\sum_{j=1}^n1/j$ and $w=v_p(T)$.
If $\rho\ne0$ and $w\le e$, the same local square-class transfer holds
for all $r\ge1$, including when every inflated leading residue is zero.

To prove this, work in a common $p$-adic splitting field $E$ for the roots
of unity, with $B_d=p^{\lfloor\log_p d\rfloor}F_d$ and $q=p^r$.
Each root of $Q_{nq}$ is uniquely $\xi\eta$ with $\xi^n=1$ and
$\eta^q=1$, excluding $(1,1)$. For every $\eta^q=1$,
$$
 B_{nq}(\eta)\equiv T\pmod{p^{e+1}\mathcal O_E}.
$$
Indeed terms indexed by $qj$ contribute exactly $p^e/j$, whereas
every other denominator has $p$-valuation at most $r-1$ and the
constant term is divisible by $p^{e+1}$. Thus the $q-1$ factors with
$\xi=1$ have total valuation $w(q-1)$ and, after this power of $p$
is removed, their product has residue $(T/p^w)^{q-1}=1$.

For $\xi\ne1$ the reductions of $\xi\eta$ and $\xi$ agree, and the
reduction of $B_{nq}$ is $(XH_m)^{p^{e+r}}$. At each such $\xi$ it
is the $q$th power of the reduction of $B_n(\xi)$, repeated for
all $q$ choices of $\eta$. Their product is the original residue
raised to $q^2$, hence unchanged since it belongs to $\mathbf F_p$.
All factors in this part are units by $\rho\ne0$. We obtain
$$
\begin{aligned}
v_p(\operatorname{Res}(Q_{nq},B_{nq}))&=w(q-1),\\
p^{-w(q-1)}\operatorname{Res}(Q_{nq},B_{nq})
 &\equiv \operatorname{Res}(Q_n,B_n)\pmod p.
\end{aligned}
$$
The valuation is even and replacing each $B_d$ by $L_d F_d$
multiplies its norm by a square unit. This proves the local
square-class assertion with the same discriminant prefactor as before.
The restriction $w\le e$ cannot simply be deleted. For $n=7$,
$p=3$, $e=r=1$ we have $\rho=1$ and $T=1089/140$ of valuation 2.
The pure-root resultant $\operatorname{Res}(Q_3,B_{21})$ is
$3^5\bmod 3^6$ (exact multiplication determinant), so it has
valuation 5, not $w(q-1)=4$. Its odd valuation changes the
predicted local square class.

The case $w=1$ only needs two leading base-$p$ digits. For
$d=\lfloor n/p^{e-1}\rfloor\bmod p$, writing $\mathcal H_a=\sum_{j=1}^a1/j$,
$$T\equiv\mathcal H_m+p\mathcal H_d\pmod{p^2}.$$
The indices of valuation $e$ give $\mathcal H_m$, the indices of
valuation $e-1$ give $p\mathcal H_d$ (complete blocks sum to zero
modulo $p$), and lower valuations contribute zero modulo $p^2$.

For $n=4489$, $p=11$, $e=3$, we have $m=3$, $d=4$ and
$\mathcal H_3/11+\mathcal H_4\equiv2+3=5\pmod{11}$, so $w=1$.
Consequently every $4489\cdot11^{2k}$, $k\ge1$, has nonsquare
discriminant over $\mathbb Q_{11}$ despite a vanishing leading
residue. The first hard-quarter term is $k=5$ ($n=116433099033889$).
This extension is not Lean-formalized in this submission.

## Every non-hard odd-square seed has infinitely many hard-quarter descendants

Let $m=a^2\ge9$ be an odd-square seed outside the third dyadic quarter.
Set $R_m=L_m\sum_{i=1}^m X^{i-1}/i\in\mathbb Z[X]$ and
$A_m=\operatorname{Res}(Q_m,R_m)$. Since $8\mid L_m$,
$XR_m=L_m(F_m-1)\equiv L_m F_m\pmod8$.
Also $\operatorname{Res}(Q_m,X)=1$, and swapping the arguments
when comparing to #227 introduces no sign. Hence #227 gives
$A_m\equiv3,7,$ or $5\pmod8$. In particular $A_m$ is odd and
nonsquare. It is positive by conjugate pairing at all roots of $Q_m$.

There are infinitely many primes $p>m$ with $(A_m/p)=-1$ and
$p\nmid R_m(1)$. An elementary proof suffices: for any finite
excluded prime set, choose a positive odd integer $b\equiv1\pmod4$
coprime to that set and to $A_m$, a nonresidue at one prime
dividing the squarefree kernel of $A_m$, and 1 modulo all other
prime divisors of $A_m$. Choose these congruences by CRT (at a prime
already in the excluded set the chosen class is already nonzero).
Quadratic reciprocity gives the Jacobi symbol $(A_m/b)=-1$, so a
prime factor of $b$ outside the excluded set has negative character.
Exclude primes at most $m$ and divisors of $R_m(1)$.

Fix any such prime. For every $k\ge1$, $N=mp^{2k}$ lies in the $m$th
band at exponent $2k$. Here $H_m(1)\ne0$. Its harmonic residue
has the same character as the seed norm $\operatorname{Res}(H_m,Q_m)$,
negative by choice of $p$ (the $L_m$ scaling of the seed has even
exponent $m-1$). Because $N$ is an odd square, the discriminant's
prefactor is a square, so $\Delta(F_N)$ is nonsquare. This uses the
seed **harmonic norm**, not the actual p-adic discriminant of $F_m$:
the seed at $p>m$ has exponent zero, and its constant term does not
disappear in the same way.

Since $2\log_2 p$ is irrational by unique prime factorization,
$\{\log_2 m+2k\log_2 p\}$ is dense on the circle even after any
finite initial segment. It hits $[\log_2(3/2),\log_2(7/4))$ infinitely
often. Thus every such seed has infinitely many descendants in the
hard quarter, for infinitely many choices of the prime. This is
not a covering theorem for arbitrary odd squares.

## Lean connection to the rational discriminant

The [checked three-PR composition](prime-power-inflation-integration.md)
proves the general seed criterion and the actual rational
discriminant obstruction for every degree $9\cdot163^{2k}$,
$k\ge1$. The general CRT construction and the singular
valuation correction are paper arguments.

## Checks and reproducibility

```sh
python3 Yamamura/Research/check_prime_power_inflation.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/prime-power-inflation.json
```

The deterministic checker tests 1,269 exact inflation cases, including
54 singular outcomes, against 319 independent Euclidean-resultant
controls and checks 16 mod-8 seed norms. It supplies the following
five explicit prime choices, including two hard-quarter seeds,
plus the separate Lean certificate for $(9,163)$ (monic harmonic residue
154, first hard-quarter $k=5$). It also checks the two-leading-digit
identity for $p=3,5,7,11$ and $e=1,2$, the pure-root congruence at
$(n,p)=(4489,11)$ for $r=1,2$, and the $w>e$ valuation counterexample. The
listed $k$ is the first hard-quarter term.

| seed $m$ | prime | harmonic residue | first hard-quarter $k$ |
|---:|---:|---:|---:|
| 9 | 11 | 10 | 5 |
| 25 | 31 | 11 | 10 |
| 49 | 53 | 26 | 7 |
| 81 | 97 | 20 | 2 |
| 121 | 131 | 54 | 10 |
