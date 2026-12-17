# Valuation orders and a forced pair of conductors

Mathematical research and formalization for
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871#issuecomment-7796087814)
and [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
[Order and parity](../../Yamamura/Research/CyclotomicValuationOrder.lean) ·
[Sign and pair](../../Yamamura/Research/TernaryConductorPair.lean) ·
[Integer control](../../Yamamura/Research/check_ternary_conductor_pair.py).

Write $H_n=\sum_{j=1}^n X^j/j$, $F_n=1+H_n$,
$A_n=\operatorname{lcm}(1,\ldots,n) F_n$ and
$R_d(n)=\operatorname{Res}(\Phi_d,A_n)$.
All conductor factors below use the same original degree $n$.
The results in `1–3 are Lean theorems. Section 4 uses a paper
application and a finite integer computation. Section 5 relates the
new theorems to bounds from other branches.

## 1. The whole valuation

For a prime $p$, $d>0$, $D\mid d$, $(p,D)=1$ and **any** $A\in\mathbb Z[X]$,
let $v$ be the exponent of $p$ in $|\operatorname{Res}(\Phi_d,A)|$.
Then
$$
                 p^v\equiv1\bmod D,\qquad \operatorname{ord}_D(p)\mid v.
$$
These are `resultant_pow` and `order_dvd`. At a zero resultant the
Lean statements use `Nat.factorization 0 = 0`. The actual resultants
with $n\ge2,d>1$ are nonzero by `nonzero_actual_resultant`.
The residue characteristic may divide $d$ itself.

By the [integer norm identity](../../Yamamura/Research/CyclotomicResultantIntegralNorm.lean)
of [#539](https://github.com/porarrirr/yamamura-conjecture/pull/539),
it suffices to work with the absolute norm of the principal ideal of
$A(\zeta_d)$. More generally, `norm_pow` works for *any* integral ideal
in a number field containing a primitive $D$-th root. Factor the ideal
into prime ideals. For a prime ideal over $p$ of norm $p^k$,
the primitive $D$-th root remains primitive by coprimality, so
$D\mid p^k-1$ by the order of the multiplicative group in the residue
field. All other prime ideals contribute 1 to the $p$-part. Multiply.
The conclusion includes powers of prime ideals and multiple orbits.

## 2. Removing conductors inside the actual discriminant

Suppose $n=BN\ge2$, $p$ prime to $B$, and $\operatorname{ord}_s(p)$
is even for each prime $s\mid B$. Then `parity_core` proves
$$
 v_p\left(\left|\prod_{1<d\mid n}R_d(n)\right|\right)
   \equiv \sum_{1<d\mid N} v_p(|R_d(n)|)\pmod2.                    \tag{1}
$$
Indeed every erased conductor contains at least one such $s$, even
when $B$ and $N$ have a common factor. Taking $N=q^2$ with $q$ prime
leaves exactly two terms. In particular for $n=(Bq)^2$ odd, unequal
parities at $q,q^2$ imply that $\operatorname{Disc}(F_n)$ is not a
rational square (`discr_of_mismatch`). This uses the existing
[full product theorem](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
with its original clearing and sign. For $B=3^a$, every $p\equiv2\bmod3$
satisfies the order requirement.

Here is an application for an arbitrary prime $\ell$. Assume
$n=(\ell^a q)^2$ odd, $a\ge0$, $q>2$ prime, and $R_q(n)$ a
nonsquare in $\mathbb F_\ell$. If the discriminant is square, there is
a rational prime $p$ with
$$
 \left(\frac p\ell\right)=-1,\qquad
 v_p(R_q(n))\ \text{and}\ v_p(R_{q^2}(n))\ \text{both odd}.         \tag{2}
$$
The assertion in Lean uses the nonsquare predicate, including the
vacuous residue hypothesis at $\ell=2$. The sign of the integer is
accounted for. `resultant_nonneg` pairs nonreal primitive roots by
complex conjugation, for every $d>2$. Factorization now supplies a
nonsquare prime of odd valuation, and such a prime must have even
order modulo $\ell$ since any element of odd order is a square.
Equation (1) gives (2) in `shared_at`.
Hence if **every** prime divisor of $\gcd(|R_q(n)|,|R_{q^2}(n)|)$
is a square modulo $\ell$, the Galois group is $S_n$
(`symmetric_of_gcd`). This sufficient test needs no multiplicities.
It can be weaker than checking the two parities.

## 3. A prime supplied by a leading ternary digit

Let $2\cdot3^e\le n<3^{e+1}$ with $e>0$.
For every $d>2$, `value_mod_three` proves
$$
                     R_d(n)\equiv\Phi_d(1)\pmod3.
$$
Indeed $A_n$ reduces to $(c X(X-1))^{3^e}$ with $c\ne0$ by the
[second band reduction](../../Yamamura/Research/SecondBandCoefficients.lean).
The first entry is monic, so the second degree can drop.
The even degree of $\Phi_d$ removes the unit and signs.

For $q>2$ prime with $q\equiv2\bmod3$, every $R_{q^j}(n)$, $j\ge1$,
is therefore $2\bmod3$. Each has some prime $p\equiv2\bmod3$
of odd valuation (`prime_power_odd`). This does not require a square
hypothesis or a given factorization. When $n=(3^a q)^2$, a square
discriminant forces the **same** such prime at $q$ and $q^2$
(`shared_odd`). Every odd depth of this type at either conductor has
to match by (1). If there is no shared odd prime of this type, the
Galois group is $S_n$ (`symmetric_of_no_shared`).
This includes $a=0$. Compare the sign argument in
[#985 §5](https://github.com/porarrirr/yamamura-conjecture/blob/05f597e6a32f16b5d1526d9909542dac9613aade/research/strategies/weighted-harmonic-orbits.md)
and the general inert-sector arguments of
[#532](https://github.com/porarrirr/yamamura-conjecture/pull/532)
and [#793](https://github.com/porarrirr/yamamura-conjecture/pull/793).
Here both supplying the prime and restricting the actual conductor
product are checked, through the Galois implication.

## 4. A thin set of residue classes at five large degrees

**Unconditional paper application with an integer certificate.** Set
$$
 q=7\cdot 2^{92}+1=34662321099990647697175478273,\quad
 D=q^2,\quad B=3^a,\quad n=B^2D,\quad 0\le a\le4.
$$
Each $R_D(n)$ has a prime $p\equiv2\bmod3$ of odd valuation **above
$n$**. In fact every prime of this type is above $n$. For $a=0,1$
we get the stronger strict lower bound $47D$ using the long-row
argument below. This counts odd valuations in the upper conductor.
They can still cancel in the full product, but by (1) the only
possible partner at the same degree is $R_q(n)$.

The [script](../../Yamamura/Research/check_ternary_conductor_pair.py)
uses Lucas' criterion with generator 3 and the complete factorization
of $q-1$ to prove primality. We have $q\equiv2\bmod3$ and
$2\cdot 3^{119+2a}\le n<3^{120+2a}$. Thus §3 supplies a prime as
claimed, initially with no size restriction. It cannot be 2, since
the leading polynomial in characteristic 2 is a monomial. It cannot
be $q$: in characteristic $q$, the primitive $q^2$-th roots reduce
to 1, the leading length is $B^2<q$, and the script checks
$\sum_{i=1}^{B^2}1/i\ne0\bmod q$.

**The order restriction below degree.** Let $p\le n$ be any putative
such prime. Section 1 implies that $g=\operatorname{ord}_{q^2}p$
is odd. Write $p^c\le n<p^{c+1}$, $j=\lfloor n/p^c\rfloor$.
As in §3 the surviving terms reduce to a unit times $H_j^{p^c}$;
$j<p$ and $j<Bq$ by separating $p\le Bq$ and $p>Bq$.
The resultant being zero modulo $p$ gives a root of $H_j$ of order
$q^2$. In particular $j-1\ge g$ by Frobenius and removal of the root
zero. See also
[#986 §1](https://github.com/porarrirr/yamamura-conjecture/blob/b5875334a103de0cd63d708a809fa9ea6ca4b0e9/research/strategies/harmonic-orbit-jets.md).

If $q\mid g$, the degree over the field of the $q$-th power of this
root is $q$, since the reduction kernel of units has size $q$ and the
lower order divides $q-1$. Thus all $q$ points of one fibre $X^q=y$
are zeros. This is impossible for $j<q$. Otherwise put $j=sq+r$,
$0\le r<q$. Of the rows labelled $1,\ldots,r$ and $r+1,\ldots,q-1$
take the longer group. Its length is at least $(q-1)/2\ge B$.
Its coefficient rows in the remainder modulo $X^q-y$ are
$$
              \sum_{i=0}^{u-1}\frac{y^i}{x+qi},
 \qquad u=s+1\ \text{or}\ s,\quad 1\le u\le B,
$$
evaluated at these distinct labels $x$. After clearing denominators
the numerator has degree at most $u-1$ and is nonzero at $x=0$.
It cannot vanish on the entire group. This elementary argument
suffices for the stated lower bound $p>n$ at all five degrees.

Hence $g\mid 7$, by $g\mid q(q-1)$ and oddness.
For the **extra interval** $n<p\le47D$ when $a=0,1$, the same
order restriction follows as follows. A relative jump would give
the full $q$-fibre for $1+H_n$. For $B=1$, the $q-1$ nonconstant
rows have numerator degree at most $q-2$, since $y$ has order $q$
and the leading coefficient $\sum_{i<q} y^i$ vanishes.
For $B=3$ use the finite test
[(6) of #987](https://github.com/porarrirr/yamamura-conjecture/blob/32ab3c618d2703be0a8194ff8866ddb4b66e5602/research/strategies/long-cauchy-rows.md)
at $t=q$, $h=7$, $K=64$. This use of #987 is on paper.
The script also checks those parameters for the larger multipliers,
where the extra interval is empty.

**Exhaustion.** We need only $p\equiv5\bmod6$ and $p^7\equiv1\bmod D$.
For $z=2^{q(q-1)/7}\bmod D$ the seven powers $1,z,\ldots,z^6$
are distinct solutions. They exhaust the solutions by cyclicity
of the units modulo an odd prime power (equivalently, at most seven
simple roots modulo $q$ and unique lifting). The script runs through
$p=kD+u$ with these least positive representatives $u$, up to
$\max(n,47D)$. It eliminates a composite if $2^{p-1}\ne1\bmod p$.
All survivors satisfy $47D<p\le n$, hence $p^2>n$ and $j=\lfloor n/p\rfloor$.
Discard $j\le g$ with $g=1$ for $u=1$ and 7 otherwise. For the
others the script checks
$$
                 \gcd(H_j/X,X^D-1)=1 \quad\text{modulo }p
$$
by repeated squaring followed by Euclidean division with monic
divisors. Every inverse used is checked by Python's modular inverse.
This rules out each remaining candidate under the assumption that
it is prime. No passed probable-prime test is taken as proof.

| $a$ | candidates | Fermat exclusions | $j\le g$ | polynomial gcd exclusions |
|---:|---:|---:|---:|---:|
| 0 | 53 | 53 | 0 | 0 |
| 1 | 53 | 53 | 0 | 0 |
| 2 | 92 | 90 | 2 | 0 |
| 3 | 848 | 833 | 13 | 2 |
| 4 | 7652 | 7496 | 136 | 20 |

The first two degrees start with binary `110`. They already admit
ordinary second-band witnesses $(151,26)$ and $(97,29)$ respectively.
The other prefixes are `111`, `100`, `100`. None is claimed to be a
new residual exclusion. The example demonstrates localization to primes
above degree without factoring the upper resultant or locating such a
prime by a search above the cutoff.

## 5. What remains on a prescribed root

As a paper consequence, suppose $n=9q^2$ is residual, $q$ prime,
$q\equiv2\bmod3$, and $q^2$ has leading ternary digit 2.
Under a square discriminant, §3 and
[#987 §5](https://github.com/porarrirr/yamamura-conjecture/blob/32ab3c618d2703be0a8194ff8866ddb4b66e5602/research/strategies/long-cauchy-rows.md)
force a prime $p\equiv2\bmod3$ with both odd depths and
$p^{q-1}\equiv1\bmod q^2$. The absolute order at $q^2$ equals
$f=\operatorname{ord}_q(p)$: it is a multiple of $f$ and divides
both $q-1$ and $qf$.

There is a further size restriction if every odd prime divisor $r$
of $q-1$ satisfies
$$
 r^5>7776\,q(q-1)^3(1+\lfloor\log_2(3q)\rfloor)^6.                    \tag{3}
$$
In that case the shared prime must exceed $n$.
Indeed if $p\le n$, the lower leading length $j$ is less than $3q$.
Apply [(6) of #985](https://github.com/porarrirr/yamamura-conjecture/blob/05f597e6a32f16b5d1526d9909542dac9613aade/research/strategies/weighted-harmonic-orbits.md)
with $e=1$, $H=2(q-1)/f$ in its notation. We obtain
$f^5<324 j(1+\lfloor\log_2 j\rfloor)^6(2(q-1))^3$.
Since $f$ is odd, (3) forces $f=1$. But $p\equiv1\bmod q^2$
is impossible here: $p=kq^2+1$ would have $k=2,4,6,8$;
$k=2$ gives a multiple of 3, $k=6,8$ give $j=1$, and $k=4$ gives
$j=2$ with just one possible nonzero root, insufficient for the
two different orders. This last implication needs the cited paper
estimates. It asserts no infinitude for the restricted inputs.

The remaining goal is to exclude all matching odd primes at the
specified degree, or to find any mismatch. Without a sign hypothesis
both individual resultants may still be squares. Neither #870 nor
#871 is closed.

Lean and Mathlib 4.36.0, CPython 3.12.16:

```sh
lake build Yamamura.Research.CyclotomicValuationOrder Yamamura.Research.TernaryConductorPair
python3 Yamamura/Research/check_ternary_conductor_pair.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/val-final.json
```
