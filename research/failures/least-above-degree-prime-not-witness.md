# The first prime above a strict-Q3 odd square is not a universal witness

**Refuted auxiliary claim.** For every odd square \(n\) in strict Q3,
if \(p\) is the least prime strictly exceeding \(n\), then the rational
discriminant of \(F_n=1+\sum_{i=1}^nX^i/i\) is nonsquare in \(\mathbb Q_p\).

At \(n=25,\ p=29\), the derivative resultant is a unit \(22\bmod29\),
equal to \(14^2\bmod29\). Since the discriminant is that resultant
times a rational square, Hensel's lemma gives a square in
\(\mathbb Q_{29}\). This is a prime-square Q3 degree, and it is
not a counterexample to Yamamura: for example at \(p=37\) the
full resultant is the nonsquare unit \(13\).

See [the angular trace strategy](../strategies/short-gap-angular-trace.md)
for four further exact counterexamples and distinct alternative
witnesses, including another prime-square degree at \(s=79\).
Moreover, at the strict-Q3 prime square `41^2`, all of the first six primes above the degree see local squares; the seventh is a nonsquare-unit witness. This refutes the bounded-window variant with a budget of up to six consecutive above-degree primes.
The correction is not to reject above-degree primes, but to require
an independent selection criterion stronger than being first.
Replay: `python3 Yamamura/Research/check_short_gap_angular_trace.py`.
