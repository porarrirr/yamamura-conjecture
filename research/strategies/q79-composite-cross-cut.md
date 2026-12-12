# Complete cross-packet noncancellation at the actual degree 79²

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7651554370), following #755/#762, #781 and #783. Exact arithmetic at one prescribed strict-Q3 prime square. The result determines the **entire cross-packet support**, not the still-open internal collision support of the upper packet.

Let q=79, n=q², A=L_n F_n, and write W_q,W_(q²) for
the actual rational conductor norms of A. Then
```
gcd(W_q, W_(q²)) = 1.
```
Moreover the exact lower critical pencil has no collision
content, its only prime at most n is 317 to exponent one,
and W_q/317 is not a square. Consequently some prime p>n
has **full discriminant valuation odd** in the lower
packet, apart from the explicit lower witness 317 and
the independent upper witness 137303 of #663. This
certifies at least three distinct full odd-valuation
primes for the actual degree, without naming the new one.
Every collision at this degree, if present, is internal
to the upper packet.

## Exact certificate by a modest composite modulus

Compute both lower norm and first jet by the degree-78
relative orbit algorithm of #762. The lower norm has
701806 bits; the gcd with its first jet is one. Take
the gcd with the primorial through n (exactly 317), check
its exponent one, and remove it before testing squareness.
Let U be the relative norm of the upper conductor weight
in the conductor-79 algebra. Its coefficient vector
is calculated by the exact fixed-channel contraction of
#762; no full scalar upper norm need be calculated.

At p=317 independently reduce Phi_79 and U and verify
gcd 1. For the remaining **entire** lower norm
`M=W_q/317`, use projected Euclidean rows modulo 2M
as in #776; all 78 quotients rely on units modulo M.
The even auxiliary modulus avoids the eager FLINT
primality test. At the end the exact projected identity
`S Phi_79 + T U = 1 mod M` is checked. Therefore for
every rational prime dividing M the two reductions have
no common root, and W_(q²) is a unit there. This avoids
factoring the lower norm and certifies **all** cross
cuts, not a bounded scan of prime factors. When the
known small p is left in the modulus instead, one
nonunit intermediate pivot at p317 occurs even though
the final polynomials are coprime there; a nonunit
pivot alone is not evidence of an overlap.

The relative checkpoint is independently checked by
evaluating original harmonic products and their first
jets at four completely split parent roots at each of
p=37447, 112339, 137303. The integer contraction is the
proof; these independent prime replays guard its
implementation.

## Replay and scope

```sh
YAMAMURA_JET_BLOCK_BYTES=125829120 python3 Yamamura/Research/produce_q79_relative_checkpoint.py
python3 Yamamura/Research/check_q79_composite_cross_cut.py
python3 scripts/verify.py
```

Run in a directory with sufficient space for the exact
checkpoint (13,773,603 bytes, bytewise SHA256
069516ba10ddaba8db1e38f45601a9665459d01264e745e5feb78bad6fcc8fdf).
The exact contraction took approximately 7m18s on a
10GB worker; the separate Bézout finish never forms the
enormous scalar upper W or J. This is an independent
pointwise proof for this prescribed prime-square degree,
not a selector for all q. Lean checks the field projection
of the Bézout certificate and the exact displayed
prime/conductor arithmetic, while the large integer
operations are checked by the separate replay.
