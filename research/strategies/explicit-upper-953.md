# A primitive isolated odd discriminant prime for 953²

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7648520395).
Target/exploration; fixed target, graph, route and verifier unchanged.
Related #735, #736 and #742.

For n=908209=953², the actual full rational discriminant has
**valuation exactly one at p=9082091**. This identifies an
explicit above-degree prime, not only a prime ideal or a
character-selected existential witness. In particular this is
outside the degree-prime and multiple-contact collision support.

Indeed p=10n+1 is prime. Over F_p the full gcd of F_n, including
its original constant one, with its derivative G_n is
X−6048412. The root has order n, not q=953, so the lower packet
has no contact at this prime. The derivative roots are simple
since p∤n. The unique Hensel lift of the critical root modulo
p² is y=59850894917502 (6048412^p mod p²). Direct harmonic evaluation gives
F_n(y) ≡ p·3292148 mod p², with divided digit nonzero. Every
other stationary root contributes a unit to the resultant.
Since p>n, clearing harmonic denominators and the discriminant
prefactor have zero p-valuation. Hence the full rational
discriminant valuation is one, regardless of any other
collision's Hasse signs.

The candidate is the first split prime where the Lucas
character in #735 is negative, as exposed by #742. The proof
uses neither an assumption that all split primes yield roots,
nor a general pointwise selector. Its unique contact is exact.

Replay with Python 3.12/FLINT 0.9:
    python3 Yamamura/Research/check_explicit_upper_953.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The script checks a full finite-field gcd and computes the
lifted digit by two forms of direct evaluation. Lean checks
the primality and the displayed arithmetic, not the
large polynomial gcd. First open: find a pointwise selector
for every requested degree rather than this specific one.
