# A single prime progression for growing odd cores and exponents

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The finite certificate below is independent of the asymptotic estimates.

## Statement

Fix $0<\eta<1/3$, $0<\lambda<1-3\eta$ and $32/37<\beta<1$.
Write
$$
 K=\log Y,\quad H=\log K,\quad
 U=\exp\left(\frac{\lambda}{\log 3} H\log H\right),\quad
 J=\lfloor K^\eta\rfloor .
$$
Use the integrated estimate (1) below for some fixed $0<\delta\le1/2$.
For all sufficiently large $Y$ there is one reduced class $b\bmod M$,
$$
 \log M\le K^{\lambda+3\eta+o(1)},
$$
containing $Y^{\beta-o(1)}$ or more primes $q$ in $(Y,Y+Y^\beta]$.
**Every** such prime works simultaneously for **every** odd $1\le u\le U$
and **every** $1\le j\le J$. At each degree $n=(u q^j)^2$, all
$\tau(n)-1$ conductor resultants
$$
 R_d(n)=\operatorname{Res}(\Phi_d,L_n F_n),\qquad
 d\mid n,\quad d>1,\quad L_n=\operatorname{lcm}(1,\ldots,n)
$$
are independent modulo rational squares, even on keeping only
prime valuations at primes above $c n^\delta$ for sufficiently small
fixed $c>0$. Independence is asserted separately at each degree.
In particular the full product is nonsquare, and the second-band test
itself gives the symmetric group by
[OddSquareCriterion](../../Yamamura/Research/OddSquareCriterion.lean).

In [#929](https://github.com/porarrirr/yamamura-conjecture/pull/929)
the same progression must work for all cores with a totient bound
of order $\log\log Y$ and a power bound below $\log\log Y$.
Here we restrict to square cores and use the stated analytic input.
The range for $u$ exceeds every fixed power of $\log Y$.
[#965](https://github.com/porarrirr/yamamura-conjecture/pull/965)
uses smooth signed labels. We use unrestricted odd labels and
select rows together across many different divisor sets.
[#973](https://github.com/porarrirr/yamamura-conjecture/pull/973)
concerns a partial rank bound at a prescribed degree. The result
here requires the progression. It does not imply detection for a
prescribed residual root.

## Local reduction and the labels

Put $V_s(n)=\prod_{1<d\mid s} R_d(n)$ for $1<s\mid n$.
Passing to these products is a triangular change with diagonal one
in the divisor order. Take a prime $p\ge5$, $2p^e\le n<3p^e$, $e\ge1$.
The only terms of $L_n F_n$ surviving modulo $p$ are at $p^e,2p^e$.
They give a nonzero multiple of $(X(X+2))^{p^e}$.
The first polynomial in the resultant for $V_s$ is
$1+X+\cdots+X^{s-1}$, monic of even degree, with values
$1,(2^s+1)/3$ at $0,-2$. Thus including possible zeros we obtain
$$
 \left(\frac{V_s(n)}p\right)
 =\left(\frac{3(2^s+1)}p\right).
$$
Monicity allows reduction even when the second polynomial drops
degree. No separability of the first polynomial modulo $p$ is needed.

Choose a prime $U<b<3U$ by Bertrand's postulate. For $s=dq^i$
where $d\mid u^2$ and $0\le i\le2j$, set $t=db^i$.
Omit $s=1$. All these labels are distinct since $b>u$.
If $q\equiv b\bmod(p-1)$ then $s\equiv t\bmod(p-1)$, so a row can
be calculated from the labels before choosing $q$.

For any nonempty subset of these labels,
$D=\prod_t 3(2^t+1)$ is nonsquare. If its largest index $t$ exceeds
3, [Granville, Theorem 1](https://dms.umontreal.ca/~andrew/PDF/PrimitivePrimeFactors.pdf#page=2)
at $r=2,s=1$ and exponent $2t$ gives a prime of odd valuation in
$2^{2t}-1$ absent from every earlier positive-index repunit.
It misses $2^t-1$, all smaller labels' factors, and 3. When the
largest index is 3 there is just the factor 27.

## Uniform short intervals of test primes

Our explicit analytic input for $E=\mathbb Q$ and all real quadratic
fields, uniformly in $x\ge2$, is
$$
 \sum_{N\mathfrak a\le x}\Lambda_E(\mathfrak a)(x-N\mathfrak a)
 =x^2/2+O_\delta\left(x^{2-\delta}\log(3|\Delta_E|)\right). \tag{1}
$$
For example, RH and quadratic Dirichlet GRH suffice with $\delta=1/2$
by quadratic factorization and
[Grenié–Molteni, Theorem 1.1](https://arxiv.org/pdf/1312.4465#page=3).
Only a fixed positive exponent is needed. No zero hypothesis or
analytic estimate has been incorporated into Lean here.

The number $h$ of labels at one pair $(u,j)$ satisfies
$$
 h=(2j+1)\tau(u^2)-1\le K^{\lambda+\eta+o(1)} .
$$
Indeed for each prime power $\ell^a\parallel u$ the contribution
to $\log\tau(u^2)$ is $\log(2a+1)\le a\log3$.
Primes through $H/(\log H)^3$ contribute altogether
$O(H\log\log U/(\log H)^3)=o(H)$. Above this threshold use
$\sum a\le\log U/(\log H-3\log\log H)$. In particular, even the
product $D_*$ over **all** labels at this pair satisfies
$\log(4D_*)\ll hT$, $T=(3U)^{2J+2}$.

Bucket the possible $u^2$ into intervals $[z,1.05z]$ with consecutive
left endpoints in ratio $1.05$. For each bucket and $j$ all degrees
under consideration belong to $[X,1.1X]$, $X=zY^{2j}$, because
$J Y^{\beta-1}=o(1)$. Use
$$
 W=(K^6 T)^{2/\delta},\qquad
 e=\left\lfloor\frac{\log(X/2.4)}{\log W}\right\rfloor,\qquad
 P=(X/2.4)^{1/e},\quad I=(P,P+P/(10e)).
$$
Then $\log W=K^{\eta+o(1)}=o(K)$, $1\le e\ll JK$,
$W\le P\le W^2$ for large $Y$. All primes of $I$ are in the common
second band since $2\exp(0.1)<2.4$ and $3/2.4>1.1$.

Sample primes in $I$ with weight $(\log p)w(p)$ where $w$ is a tent
of height one over $I$. Set $R=P/(10e)$. The total weight is
$R/2+o(R)$, and for **any** indicated nonempty product $D$ at an
individual pair the weight with $(D/p)=-1$ is at least $R/4-o(R)$.
To see this, take the second difference of (1) at the two endpoints
and midpoint, multiplied by $2/R$. The main term is $R/2$ and the
error for $\mathbb Q$ or $\mathbb Q(\sqrt D)$ is
$$
 O(P^{2-\delta}\log(4D_*)/R)=o(R),
$$
because $e^2 hT=o(P^\delta)$. Rational higher prime powers cost
$O(\sqrt P\log^2 P)=o(R)$. Split primes contribute twice their weight
to the ideal sum, bounding their weight by $R/4+o(R)$.
All primes dividing $2D_*$ have combined weight $O(\log(2D_*))=o(R)$.
We can also discard $p\equiv1\bmod b$ at cost
$O((R/b+1)\log(2P))=o(R)$ since $\log P=o(U)$.
In particular a draw, with probability at least $1/3$, is a unit
on the **entire** label set of this pair, satisfies $b\nmid p-1$,
and detects the given subset.

## Row selection and the progression

In one bucket at fixed $j$, take $h_0$ the largest row length and
make $10(h_0+\log(2U))$ independent draws rounded up. There are at
most $U2^{h_0}$ nonempty subsets over all the pairs in this bucket.
The union bound $U2^{h_0}(2/3)^{10(h_0+\log(2U))}<1$ yields a
simultaneous choice. Drop draws with $b\mid p-1$. For each individual
pair use only rows with no zero in its own set. Every nonzero binary
column combination is detected by some such row, hence the sign
matrix has full column rank. Repetitions of a row may be dropped.

Take $M$ to be the lcm of $p-1$ over all retained primes in all
buckets and exponents. Then $(b,M)=1$ and
$$
 \log M\ll J(1+\log U)
 (K^{\lambda+\eta+o(1)}+\log(2U))\log(2W)
 \le K^{\lambda+3\eta+o(1)}=o(K).
$$
Use [Thorner–Zaman, Theorem 1.1 and (1.7)](https://arxiv.org/pdf/2108.10878#page=2)
with modulus $M$, right endpoint $Y+Y^\beta$ and length $Y^\beta$.
Even with an exceptional zero their main-term multiplier is
$\gg M^{-1/2}$ by (1.2) and (1.7). Thus the weighted main term is
at least $Y^{\beta-o(1)}$, exceeding the required threshold for a
fixed margin below $\beta-32/37$. The relative error tends to zero
as $\log M=o(K)$, giving the stated prime count.

Each prime $q$ so obtained makes every selected row valid. Nonzero
sign vectors show nonsquareness and positivity of the corresponding
products follows from conjugation. For $3n/4<p<9n/10$ the reduction
of $L_n F_n$ is a unit times $X^p$, so every $R_d$ is a square unit.
If a nonempty product of $R_d$ had squarefree part $D$ with
$\log D\le c_0 n^\delta$, apply the preceding tent argument to $D$
in this last interval with $P$ replaced by $3n/4$ and $R=3n/20$.
The error is $O_\delta(c_0 n)+o(n)$, hence small enough for a negative
test for sufficiently small $c_0>0$. This contradiction and
$\sum_{p\le c n^\delta}\log p=O(c n^\delta)$ prove the deletion claim.

## Finite certificate without the analytic input

Run with CPython 3.12.16, standard library only.

```sh
python3 Yamamura/Research/check_common_progression.py
```

Here $Y=5\cdot2^{2046}$, $b=1009$, $M=\mathrm{lcm}(1,\ldots,640)$.
For every prime $q\equiv b\pmod M$ in $[Y,1.01Y]$ the program
checks the ranks for **all** odd $u\le1001$, $1\le j\le3$.
It selects rows at primes $p\le650000$ with $p-1\mid M$ using integer
bounds at both endpoints. Rows with zeros are discarded. The ranks
are computed by binary elimination, separately at each degree.

For a certified instance, let $R=647^{110}$ and let $q_0$ be the
least integer at least $Y$ congruent to 1 modulo $R$ and to $b$
modulo $M$. Set $q=q_0+93RM$. The script checks $q$ lies in the
interval, $R^2>q$, $2^{q-1}\equiv1\pmod q$ and
$\gcd(2^{(q-1)/647}-1,q)=1$. Thus for every prime divisor of $q$
the order of 2 is divisible by $R$, forcing the divisor above
$\sqrt q$. This proves primality.

The 1,503 matrices all attain full rank, with 76,992 pivots in total.
The largest rank is 440 at $(945,3)$. There are 5,244 distinct
selected primes from 1,009 to 380,287 and the lcm used has 915 bits.
For this 2,049-bit prime $q$, 330 degrees lie in the third quarter,
including $q^2$. The SHA-256 of the ordered pivot input rows is
`e8dc6478829a7060df1dd0a2749d42f2ae44686acb9b917e54cf7349baf3c995`.
The certificate gives full independence before any row deletion.
It uses the actual second-band criterion, so none of these examples
is a residual root. No effective asymptotic threshold is inferred.
