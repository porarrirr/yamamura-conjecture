# No arbitrary-band fixed cap on mixed conductor support

Rejected extension of #513 (target/#1): in every fixed odd-prime leading
band, sufficiently many distinct prime divisors in a conductor, or in
an exact prime-support block, force the actual local norm to be square.

At p=19, band 3, take a strict-third-dyadic-quarter odd square s²
with s containing j distinguished primes 5 mod 18 to exponent one,
where j is an arbitrarily large positive multiple of 3. The
individual conductor formed by their product and the corresponding
exact support block are both nonsquare in Q_19, even while the whole
discriminant is square in Q_19 for s=e times that product with
e=1 mod 18, prime to 3, 19 and the distinguished factors.

The 18th-order leading root has a nonconstant profile on a
3-cycle after quotienting by inversion. Its differences repeat
instead of becoming nilpotent. This does not affect the actual
2-primary cap in #513. Existence of the strict-Q3 controls, the
identity for the rational local bit, exact finite examples, and
commands are in [the strategy](../strategies/frobenius-inversion-support.md).
