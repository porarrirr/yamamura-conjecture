# Second-band witnesses from fourth roots

[Prime roots](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [composite roots](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The proofs in [QuarticBandTwo.lean](../../Yamamura/Research/QuarticBandTwo.lean)
use the existing `OddSquare.Detects` and `Detects.tower`. The new
calculation uses the value at 6 of a Jacobi symbol with denominator
$4^d+1$. For comparison, [#170](https://github.com/porarrirr/yamamura-conjecture/pull/170)
uses the 2-adic order of $n-1$, and
[#204](https://github.com/porarrirr/yamamura-conjecture/pull/204)
uses shifted indices and the value at 51.

## Candidate supply and the exact order

For each integer $d>1$, $4^d+1\equiv17\bmod24$. Thus
$$
    \left(\frac6{4^d+1}\right)=\left(\frac6{17}\right)=-1.
$$
By multiplicativity a prime divisor $p$ exists with 6 nonsquare
modulo $p$. Necessarily $p>5$. This is `supply`. By definition
`Candidate d p` includes these two conditions and $(2^d)^2=-1$ in
$\mathbb F_p$.

For prime $d=q$, the order of $2^q$ is four. The order of 2 is
therefore divisible by four and divides $4q$. Order four would
imply $p\mid15$, so the order is $4q$ (`exact_order`). Thus
`prime_supply` gives different candidate primes for distinct
prime divisors of any fixed odd square. Each has $p\equiv1\bmod4q$.
Neither size nor membership in a particular band follows.

The same argument gives a short primality certificate (`certify`).
If $N>5$ divides $4^q+1$, is coprime to 30 and satisfies
$N<(4q+1)^2$, then every prime factor of $N$ is at least $4q+1$.
It follows that $N$ itself is prime. If also $N\equiv13,17\bmod24$,
the Jacobi test at 6 supplies the remaining condition.

## Transfer to the actual degree

Let $n=m^2$ with $m$ odd, and assume $d\mid n$. Since $n/d$ is
odd, $x=2^n\bmod p$ still satisfies $x^2=-1$. Write $n=4k+1$.
Then
$$
       (x+1)^2=2^{n+1}=(2\cdot(2^k)^2)^2.
$$
The two signs give $3(x+1)=6z^2$ with $z=2^k$ or $x2^k$, both
nonzero. This is the calculation in `fourth`. Hence if
$2p^e\le n<3p^e$ for a positive $e$, `Candidate.detects` produces
the actual second-band witness. In `family` we obtain an order-$4q$
prime for every prime $q$ and deduce nonsquareness of the discriminant
and the full symmetric group for every such odd $m$ with $q\mid m^2$,
also after replacing $m$ by $mp^a$ for any $a\ge0$.
The band inequalities are explicit hypotheses.

## Which conductors have negative symbol?

This section is a paper argument. We keep the **same** $n=m^2$
in every resultant $R_d=\operatorname{Res}(\Phi_d,L_nF_n)$, and
write $W_D=\prod_{d\mid D,\ d>1}R_d$ for $D\mid n$. Let $q\mid m$
be an odd prime and $p$ a candidate for $q$ satisfying the band
inequalities. Set $\chi=(\cdot/p)$ and $\epsilon=\chi(2)$.
Then the following formulas hold together.

1. $\chi(W_D)=\chi(3)\epsilon^{(D+1)/2}$ for every $q\mid D\mid n$.
   In particular $\chi(W_{q^2})=\chi(W_n)=-1$, so the product of
   all conductors outside $\{q,q^2\}$ has positive symbol.
2. For $a\ge2$, $q^a b\mid n$, $q\nmid b$, one has
   $\chi(R_{q^a})=\epsilon^{(q-1)/2}$ and, if $b>1$,
   $\chi(R_{q^a b})=1$.
3. If $1<b\mid n$ and $q\nmid b$, then $\chi(R_b R_{qb})$ equals
   $\epsilon^{(r-1)/2}$ for $b=r^j$ a prime power and is one if
   $b$ has at least two different prime factors.

In particular **the upper symbol at $q^2$ is negative** exactly
when $q\equiv3\bmod4$ and $p\equiv13\bmod24$.
The lower symbol at $q$ is its opposite. Indeed $p\equiv1\bmod4$
and 6 nonsquare imply $p\equiv13,17\bmod24$. These are nonzero
unit symbols at a test prime, not odd valuations at that prime.

To prove the formulas, reduction of the cleared polynomial leaves
$(L_n/(2p^e))X^{p^e}(2+X^{p^e})$. The scalar has even norm exponent,
and the primitive roots have product one for each odd index $d>1$.
Frobenius permutes the reduced multiset of roots, including
multiplicities, since the polynomial is defined over the prime
field. This also works if $p\mid m$. Thus $R_d$ has the square class
of $\Phi_d(-2)$ locally, and $W_D$ that of $(2^D+1)/3$. No factor
vanishes, as $2^D=-1$ would imply $2^n=-1$ while $(2^n)^2=-1$.

For $q\mid D$ we have $(2^D)^2=-1$, so $1+2^D=\pm 2^{(D+1)/2}$.
Both signs have the same character because $-1$ is square. This
proves (1). The ratio of symbols for $D=q^a b$ and $D/q$ with
$a\ge2$ equals $\epsilon^{(q-1)/2}$ independently of $b$.
It is the product of $\chi(R_{q^a f})$ over $f\mid b$, proving
(2) by divisor inversion. Likewise $W_{qb}/W_q$ has symbol
$\epsilon^{(b-1)/2}$ and is the product of $R_f R_{qf}$ over
$1<f\mid b$. The function $b\mapsto\epsilon^{(b-1)/2}$ is completely
multiplicative on odd numbers. The proposed prime-power values in
(3) and ones elsewhere give exactly that divisor product, proving
(3) by uniqueness.

## Nonempty bands with a prescribed prime divisor

For each odd prime $q$ keep **one fixed** $p$ from `prime_supply`.
For every positive multiple $t$ of $q$ take
$$
                  m_t=3(p^t-1)/2+q.
$$
Since $4q\mid p-1$, the root $m_t$ is odd. Also $q^2\mid p^t-1$
by the binomial theorem, so $q$ divides $m_t$ exactly once. As
$3\le q<p/4$, one has $3/2<m_t/p^t<7/4$, and for $t\ge3$ even
$m_t/p^t<5/3$. Thus $2p^{2t}<m_t^2<3p^{2t}$.
Moreover $p\nmid m_t$ because $2m_t\equiv2q-3\bmod p$.
Infinitely many of these degrees are in the strict third dyadic
quarter: $\log_2(m_t^2)=2t\log_2 p+\log_2(9/4)+o(1)$ and the
rotation along multiples of $q$ is irrational. This explicit choice
of roots is a paper application of `family`. The root is allowed
to vary, which does not settle a specified prime square.

## Explicit roots and scope

* `beyond` verifies primality of $q=1284739$, the third dyadic quarter
  and a witness $p=574514724977=4\cdot111796q+1$ in Lean. Here
  $q^2=1650554298121$ and $4^q=-1\bmod p$. The large modulus is
  certified by the order argument. The bound used for the existing
  [finite prefix](../../Yamamura/Research/OddSquareReduction.lean)
  is $m<1284239$. The witness at this particular larger prime
  does not extend the whole prefix. `beyond_tower` proves
  nonsquareness and the symmetric group at $(qp^a)^2$ for all $a\ge0$.
* `mixed` uses $d=45$, $p=181$, $e=49$ to prove the same two conclusions
  for $3^{48}5^{126}181^{2a}$, $a\ge0$. The case $a=0$ independently
  verifies the Galois conclusion for the mixed example in
  [#1021](https://github.com/porarrirr/yamamura-conjecture/pull/1021).
  It does not verify the full conductor matrix there.

The [integer check](../../Yamamura/Research/check_quartic_band_two.py)
runs through all 1228 odd primes $q\le10000$, of which 239 are in the
third quarter. It inspects every possible $p=4aq+1$ in the band
(the endpoints force $q/12-1<a<q/8$), finding 46 hits on 46 roots,
16 in the third quarter. There are 16 hits with negative upper
symbol across all quarters. It also scans the third quarter from
1284239 through the first hit at 1284739. In this prime-root scan, $p>4q$ forces $e=1$. Trial division independently
checks the primes returned. For the mixed formulas it also checks 160 nontrivial divisor entries,
using $(q,p)=(3,13),(5,41),(7,113),(17,137)$ and $m=m_q p^a$ for
$a=0,1$ from the construction above. It takes all divisors of the
part of each $m^2$ supported on primes below 250 and extracts
$\Phi_d(-2)$ successively by exact modular division. These counts
and the individual symbols have not been formalized.

Use Lean and Mathlib 4.36.0 and CPython 3.12.16.

```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 Yamamura/Research/check_quartic_band_two.py
lake build Yamamura.Research.QuarticBandTwo
python3 scripts/verify.py --report .lake/quartic.json
```

[An obstruction](../failures/quartic-band-only.md) shows why one
cannot simply drop the interval condition. The unresolved goal is
still an odd rational valuation after combining every conductor at
each prescribed residual input. Every actual second-band hit lies
outside that residual set.
