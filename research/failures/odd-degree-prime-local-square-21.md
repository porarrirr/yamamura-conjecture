# Odd valuation of a degree prime need not force a local witness

Affected obligation: #1, non-square degree route. See [counting note](../strategies/nonsquare-smooth-upper-counting.md).

Rejected claim: for every nonsquare n=1 mod 4 and every prime p dividing n to odd order, disc(F_n) is not a square in Q_p.

Counterexample: n=21, p=3. With L=232792560 and P=Res(L F_21, 1+X+...+X^20), the exact integer result is P=972 mod 2187, so 21P=729 mod 2187. Since L^20 is a square, the discriminant has even valuation (-34) and its normalized unit is a square modulo 3. This is a local square by Hensel lifting. The cancellation of the odd degree valuation by the odd norm valuation is genuine.

Replay: `python3 Yamamura/Research/check_nonsquare_smooth_upper.py` (Python 3.13.5, SymPy 1.14.0). This does not refute the weaker existence of a witness among degree primes or the global conjecture. The unit-norm criterion in the linked note remains valid.
