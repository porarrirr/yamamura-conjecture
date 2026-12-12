# Two independent residual rows at the actual degree 7307²

Scope #1 comment 7649027541; applies the parity method of #594 and
#745. Pinned arithmetic dependencies: #594
`1dacc86ac785ab7bfd11b24ffc74b46aaf0784e4` (complete low support);
#750 `6bcb34873958f7eb1120fd2ffa9405f7e63e18d6` (identified prime).
No graph or endpoint edits.

## Exact result

At q=7307, n=53,392,249, the full discriminant has odd valuation
at **at least two distinct rational primes greater than n**. One
is the valuation-one p*=20,395,839,119 from #750. A second
has not been identified. There are at least three above-degree
primes with odd valuation in at least one of the two packets.

As in #594, let U, V be the positive integral lower and upper
cyclotomic norms of the LCM-cleared harmonic polynomial. The
discriminant has squareclass UV. The pinned exact below-degree
screen retains only p0=102299 in U, nothing in V; this includes
all possible odd valuations, not all even positive valuations.
The independently located p* has parity vector (0,1).
The two old dual masks are not enough after its deletion:
their former identity rows become (1,1) and (0,0).

Instead use the following fresh Band-2 probes. In each row,
t=-2 modulo l, u=t^q, v=u^q, and the actual two packet
characters from the reduction of the cleared harmonic polynomial
are (chi(t−1)chi(u−1), chi(u−1)chi(v−1)). Every listed
character is nonzero; the probe primes do not divide U or V.

| l | u | v | actual pair | chi(p0) | chi(p*) |
|---:|---:|---:|:---:|:---:|:---:|
| 22247143 | 12972937 | 5313375 | (−,+) | + | + |
| 22248091 | 5910300 | 12210305 | (+,−) | + | + |

Both primes lie in [n/3,n/2] with 2l≤n<3l, l²>n, and l≡3
mod 4. As in #594, H₂=X(X+2)/2 after eliminating the leading
p-power part; products of the nonconstant stationary terms over
the two cyclotomic orbits give the stated pair. The scalar
denominators appear to even powers. Neither low support nor the
known full witness contributes to either of these character sums.

Over F₂, the two aggregate valuation rows on primes p>n other
than p* are (1,0) and (0,1), hence their underlying rows span F₂².
At least two distinct residual primes occur in that span, and at
least one has unequal packet parities. The latter prime has odd
full discriminant valuation. Adding p* gives the two full odd
witnesses and the three packet-odd primes. It need not be that both
of the residual independent rows have odd **full** valuation.

## Verification and boundary

Lean checks both prime tests, the exact Legendre arithmetic and
the generic weighted-row implication. The number-field norm linkage
is a written proof using #594; the all-low support screen and the
large #750 witness localization are exact external computations,
not kernel-computed facts here.

```sh
curl -fsS https://raw.githubusercontent.com/porarrirr/yamamura-conjecture/1dacc86ac785ab7bfd11b24ffc74b46aaf0784e4/Yamamura/Research/check_prime_square_block_above.py -o /tmp/block594.py
python3 Yamamura/Research/check_q7307_residual_rank.py /tmp/block594.py
python3 scripts/verify.py
```

A general mechanism guaranteeing a new negative probe that
annihilates the actual overlap support at any prescribed strict-Q3
degree remains open. This result does not locate the second prime
or treat the two old Hasse signs as independent assumptions.
