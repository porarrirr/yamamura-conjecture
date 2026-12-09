Ref #1 (target/exploration), PR #186, `research/strategies/minus-even-cyclotomic-witness.md`.

Rejected auxiliary claim: every odd square n>1 admits a prime p in a second band 2p^e<=n<3p^e, e>=1, with ord_p(-2)=r>1 for some squarefree r|n-2.

Counterexample: n=49, n-2=47 is prime, so r=47 is the only eligible order. If p is prime of that order, 47 divides p-1 and p is odd; hence p>=95>49/2. No exponent e>=1 can satisfy the band inequality. The exact check is included in `python3 Yamamura/Research/check_minus_even_cyclotomic.py`.

This refutes only pointwise admissibility of the restricted candidate-prime selection, not the Yamamura conjecture (n=49 is covered by #151). The general candidate existence lemma and even-shift route remain useful for degrees where admissibility can be verified.
