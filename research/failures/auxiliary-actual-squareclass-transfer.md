# Direct transfer from auxiliary primitive primes to actual norm factors fails

Refs #1, #141/#162/#164/#201, #73/#96. The auxiliary private-prime rank results are not disputed.

Refuted claims: an odd-valuation prime of exact order 2n in (2^n+1)/3 must give an odd valuation in the actual cyclotomic norm R_n, must give a nontrivial local squareclass there, or must witness nonsquareness of disc(F_n). Also false: full independence of actual factors can always be detected using only primes dividing the auxiliary seed.

For n=441 and p=3529, ord_p(2)=882 and v_p(2^441+1)=1, but all eight actual norms R_d are p-adic units with square residues. For n=49 the complete auxiliary support is 43 and 4363953127297, disjoint from the actual norm support; the actual local character matrix has rank one, with zero maximum-index column, despite actual rank two. Both degrees are hard-quarter squares. Details, exact residues, stationary lift and a positive control at n=441,p=883 are in [the strategy note](../strategies/actual-auxiliary-cyclotomic-squareclass-separation.md).

Replay: python3 Yamamura/Research/check_actual_auxiliary_squareclasses.py. Exact standalone Python/SymPy replay PASS; Lean and repository verification not run. This does not refute the weaker existential claim of an actual private prime or the target conjecture. Any remaining auxiliary route must supply additional information about the actual critical values, not simply repeat an auxiliary rank argument.
