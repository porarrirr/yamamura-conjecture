# Two new private conductor-9 primes and full residual rank at 237²

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#709](https://github.com/porarrirr/yamamura-conjecture/pull/709),
[#711](https://github.com/porarrirr/yamamura-conjecture/pull/711),
[#725](https://github.com/porarrirr/yamamura-conjecture/pull/725),
[#726](https://github.com/porarrirr/yamamura-conjecture/pull/726).
Mathematical exploration; no endpoint, route, graph or verifier edits.
This is an independent alternative to the fully lifted fibre question:
it finds another odd full-discriminant prime **without** attributing
it to the conductor-79 residual norm.

Let n=237²=56169=9·79², L=lcm(1,…,n), A=L F_n and
W_d=Res(Phi_d,A) for d>1 dividing n. In order use the eight packets
(3,9,79,237,711,6241,18723,56169). All W_d are positive by complex
conjugate pairing and nonzero by the dyadic unit. Their product
has the rational discriminant squareclass.

## Select a prime at which every 79-packet has even contribution

For any rational p away from n with (p/79)=−1, ord_79(p) is
even: otherwise its odd order would divide 39, not 78 alone.
Every conductor divisible by 79 then has even residue degree
at p. The valuation of its cyclotomic norm is the sum of local
depths times this even degree, and hence is even. Thus the
*entire* odd discriminant parity in this sector comes from
the low packets W_3 W_9. This separation works generally for
an odd square with a distinguished odd prime factor q:
a nonresidue modulo q has even order modulo q. It supplies
no nontrivial low packet for a pure prime-power degree.

At n=237² the exact integer norms W_3 and W_9 have 162022 and
486066 bits and residues 16 and 20 modulo 79. After removing
their below-degree odd factors 19,61,73, their product is 77
modulo 79, a nonresidue. Thus it has an odd-valuation prime
p with (p/79)=−1 above the degree. Such a prime is 1 mod 3 since
otherwise the residue degrees of both low packets are even.
No upper resultants are needed for this selection. The optional
bounded gcd search through 10^8 across this sector finds
the one divisor p=**1064269**, with exponent one. It is 60
modulo 79, a nonresidue. The exact norm depths in W_3,W_9 are
0,1, independently certifying odd full valuation by the sector
argument.

In fact its valuation is exactly one: a separate direct
gcd of F_n and the whole critical polynomial S_n modulo p
gives the single root 222958 of order 9. Its n-torsion lift
modulo p² is 224038425879, and direct evaluation gives
F_n(lift)/p=109456 modulo p. This is a genuine full rational
odd witness, not a lower or upper ideal with possibly cancelled
norm. The same sector gives p=**170184871**: the whole critical
gcd is the singleton order-9 root 130856998, whose lift is
3935727792728488 and divided digit is 7539589. Its residue
69 modulo 79 is also a nonresidue, and the low norm depths
are independently 0 and 1. The three previously known above-degree witnesses
129403, 238897 and 1324158817 are replayed by the same full
gcd and first lift digit.

### Two more full odd primes, beyond the bounded search

The exact gcd of W_3 and W_9 is **9**. After removing
the recorded odd factors separately, W_3/61 and
W_9/(19·73·1064269) are 43 and 3 mod 79, respectively,
both nonresidues. Each therefore has an odd-valuation
prime in the nonresidue-79 sector. Since these residual
norms are coprime away from 3, the two primes are distinct
and cannot cancel across the two low packets. Higher
packets have even valuations there by the residue-degree
argument. The exact sector sieve through 10^8 found
only the newly explicit p=1064269 before it was removed.
Consequently **two distinct further primes above 10^8**
give odd full-discriminant valuations, one from each of
the conductor-3 and conductor-9 packets, outside the
first four explicit primes. The bigger sector sieve through
10^9 finds exactly 1064269 and 170184871, both at conductor 9.
The conductor-3 residual still has character −1 at 79,
so its full odd prime is **above 10^9**, different from all
five explicit primes. At the intermediate stage after
removing only 1064269, the product of the two residual
norms is a square modulo 79: testing the product alone
would have lost both witnesses.

## Complete below-degree parity, not just a progression screen

At odd p not dividing n, use P=p^e the top power at most
n and b=floor(n/P). The normalized polynomial P F_n
reduces to H_b(X)^P, where H_b(X)=sum_{j=1}^b X^j/j.
Off the identity, the critical roots are checked by a short
gcd of H_b/X against X^n−1 after reduction modulo that row.
The only low tame contacts and their exact lift digits are:

| p | roots | conductors | divided digits |
|---|---|---|---|
| 19 | 5 | 9 | 6 |
| 61 | 13 | 3 | 46 |
| 73 | 2 | 9 | 47 |
| 1423 | 1054,1205 | 79,711 | 243,905 |
| 3319 | 320 | 237 | 1297 |

Each is an unramified linear root with exact depth one;
1423 has even full valuation but must be removed from two
different packets. At 79 the short H_9 gcd with the tame
n-torsion X^9−1 is 1, so no positive depth anywhere.
At 3 the only possible tame root is the identity (H_2/X
has only root 1). Consequently only W_3 and W_9 can contribute;
their exact 3-valuations are 2 and 6. At 2 all A-values are
units. These facts account for **all odd valuations**
at or below n in each separate packet.

## Residual parity matrix forces another full odd prime

From each W_d remove one copy of each prime of known odd
valuation through n and each of the five verified above-degree
primes in its own packet. Call the quotients R_d. None of the
removed primes is an odd divisor of any R_d. All odd support
of R_d comes from primes above n not among the five witnesses.

For the auxiliary primes 5,7,11,13,17,23,31,41, compute the
residue resultants of the same H_b rows for each packet.
The P-th power does not change the resultant in F_p;
the omitted clearing scalar (L/P)^phi(d) is a square.
Divide by the recorded removed primes before taking the
quadratic character. The masks (bits follow the order of the
eight conductors) are

    53,38,8,18,167,162,21,226.

They have rank 8 over F₂. Thus **every nonempty subproduct**
of the residual eight actual factors is nonsquare. In particular
their full product is a nonresidue at 17 (mask 167 of odd
weight). This proves one more full odd rational valuation
at a prime p>56169, distinct from all five explicit witnesses,
with (p/17)=−1. Its identity is not claimed, and it could be one of the
unlocated conductor-3 witness already forced above.

In addition, the character matrix factors through the
valuation-parity vectors of the primes of the R_d. Rank 8
forces at least eight distinct rational primes above n,
outside the five removed ones, with odd valuation in at
least one packet. It does **not** imply eight further odd
full-discriminant valuations; a rank direction with an even
number of odd packet coordinates can cancel in the full product.

## Verification and next issue

Replay with Python 3.12, FLINT 0.9 and SymPy 1.14:
`python3 Yamamura/Research/check_q237_rational_sector_rank.py`.
Optional discovery replay:

    g++ -O3 -std=c++17 Yamamura/Research/sieve_q237_nonsquare_sector.cpp -o /tmp/yam-sector-sieve
    python3 Yamamura/Research/check_q237_rational_sector_rank.py --sector-sieve /tmp/yam-sector-sieve

The default sieve processes 12711947 eligible primes <=10^9
via product gcds of the small exact low norms. Use
`--sector-bound 100000000` for the shorter 1440582-prime
replay. It is not needed to check the explicit primes or
the basic forced existence above n, only the stated larger cutoff. Lean checks
the even-residue parity and full-rank finite word; the actual
valuation computations and norm/character link are written
mathematics and exact arithmetic. The 79-sector does not control
the fully lifted overlap of the conductor-79 residual measured
in #726, and need not be available at n=q² with q prime.
