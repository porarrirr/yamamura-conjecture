# Kernel-checked actual angular block certificates

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7578103855)),
#536, #538–#541. Stacked on #541 at
`fd71de693114ebfbaf726a6c930d0fe387de6be3`. The earlier selector
tested the whole retained product at one prime, or tested two different
detector primes. This module tests arbitrarily many **disjoint blocks
at the same detector**, which also applies if their signs cancel in
the whole retained product.

For the LCM-cleared truncated logarithm, let D be the actual
nonidentity conductors and R_d their absolute integer resultants.
At a detector prime q and cutoff B, a certificate for S⊆D supplies:
1. an exact factorization ∏_{d∈S} R_d = A U, where all prime
   factors of A are ≤B;
2. a nonsquare residue U mod q, with all q-nonresidue primes
   of odd exponent in U >B;
3. for every such surviving prime p of odd exponent in the block,
   even valuations in each q-free conductor outside S. This can
   be supplied by excluding relevant primes from the gcd of U
   with the complementary q-free product.

Only qualified odd exponents need a lower cutoff. There is no demand
that U be free of *all* small primes; positive-character or even-depth
ones can remain. All q-divisible conductor exponents are automatically
even at a surviving p by #541. The extracted prime has odd exponent
in the whole actual integer conductor product. Because the odd
contribution is confined to S, a family of pairwise disjoint blocks
gives an **injective map** to primes >B, not just a list of
nonsquareness tests. Any nonempty such family rules out a square
rational discriminant at an odd-square degree.

`two_of_nine_mul_square` specializes this to n=9q² with two coprime
retained integers at conductors 3 and 9. The other q-free indices are
eliminated by a checked divisibility proof, not an enumeration of
high norms. `mod_three_eq_one_of_odd_three_or_nine` verifies the
prime-census filter used in #540, including nonsplit residues at
conductor 9. `above_of_batch_coprime` separates the arithmetic batch
gcd from the proof that the batch covers all eligible small primes.

The numeric input for #540 remains externally reproducible exact
arithmetic; this PR verifies the general inference on the actual
polynomials, not their million-bit numerical norms or that census
inside the Lean kernel. No new degree coverage. The next mathematical
obligation is to derive a negative block and its collision certificate
uniformly, or a different degree-dependent witness. The existence of
certificates for every Q3 odd square is not assumed or claimed.

```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

## Lean verification status

`Yamamura.Research.ActualAngularBlockCut` compiles under Lean 4.36 and is kernel-checked: block nonvanishing and factorization over conductor indices, the certificate-to-odd-prime-exponent implication `exists_of_certificate`, injectivity of the distinct odd-valuation prime family from pairwise disjoint certified blocks (surviving even when the total angular sign is `+1`), and the batched coprime cutoff forcing witnesses above the cap. Registered as graph node `actual-angular-block-cut-input`. Certified negative blocks for every Q3 odd square and degree-adaptive witnesses remain unformalized.
