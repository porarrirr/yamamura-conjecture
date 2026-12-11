# One new explicit prime and a conductor-specific companion at degree 441

Refs [#1 scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7590640430), #472 and #575. This is a pointwise discriminant result, not new degree coverage, and leaves the fixed target unchanged.

## Full discriminant valuation at 761671

Put n=441, F=1+Σ X^j/j, and G=1+X+…+X^440=F'. Since F has leading coefficient 1/441 and the sign in the discriminant identity is positive, disc(F)=441 Res(G,F). Take p=761671. The denominators are units modulo p². The exact data are

| datum | value |
| --- | ---: |
| gcd(F,G) over F_p | X−13397 |
| order of 13397 over F_p | 7 |
| lifted root r mod p² | 480455225158 |
| F(r) mod p² | 215625251745 = 283095 p |

The checker constructs Q by monic synthetic division and independently verifies the coefficientwise identity G=(X−r)Q modulo p². Its mod-p check of gcd(F,Q)=1 makes Res(Q,F) a unit modulo p². Multiplicativity and Res(X−r,F)=F(r) now give exactly one factor of p in the full discriminant, not just in a single norm. An independent exact 6-by-6 determinant reconstructs the cleared conductor-7 norm, whose residue modulo p² is 561152730869 (also depth one).

Discovery is reproducible without a large factorization: if A is that cleared norm, gcd(2^lcm(1,…,31)−1,A)=761671; the same test with 30 gives 1. This works on this norm, not uniformly. This prime is distinct from the four above-degree primes obtained in #575: it is 1 mod 3 and 1 mod 7, and is neither named prime 491 nor 883. Thus there are at least five distinct above-degree odd valuation primes at this one degree.

## The 3-inert companion lies in the conductor-49 factor

Let L=lcm(1,…,441) and B=Res(Φ_49,LF). Compute the cleared norms A and B by multiplication matrices in the monic cyclotomic bases, followed by fraction-free exact elimination (bit lengths 3,809 and 26,669). Exact integer gcds give gcd(A,B)=gcd(A,L)=gcd(B,L)=1. The second lifted-root certificate verifies depth one at 491, and B/491 is a positive odd integer congruent to 2 modulo 3. It therefore has an odd-valuation prime p≡2 modulo 3. Such a prime is not 491 and divides neither A nor L. In particular p>441.

For p not dividing 49, the p-adic valuation of the conductor-49 norm is a sum of integer local valuations weighted by the common residue degree ord_49(p), so odd valuation requires this order to be odd. Necessarily p mod 7 is 1, 2, or 4. Conversely the exhaustive scan may test all primes in these three classes without having to know their actual valuation. In all the other conductors dividing 441 except 7 and 49, the conductor is divisible by 3. Since p≡2 modulo 3, their residue degrees are even; their norm valuations cannot cancel an odd parity. Conductor 7 is excluded by gcd(A,B)=1. Thus the sign of the single quotient B/491 forces a prime odd in the **full** discriminant, without a factorization of that quotient.

The exact segmented sieve and balanced integer-product gcd audit found no divisor of B/491 at any of the 1,333,807,217 eligible primes in [5,131000000000). Primes 2 and 3 are excluded by gcd(B,L)=1, and the upper endpoint is not prime. This strengthens the previous strict one-billion lower bound to **131 billion** and identifies the conductor where the companion survives, but does not identify that companion prime. The hexadecimal positive quotient (no prefix or newline) has SHA-256 `f06474bf5e4f2ada96b72b83db9b814a9cf955314575f2a14f26e221436aad87`.

## Replay

From the repository root:

```sh
python3 Yamamura/Research/check_explicit_above_degree_prime.py --norm49 /tmp/yam441-norm.txt
g++ -O3 -std=c++17 Yamamura/Research/check_companion_prime_bound.cpp -lgmpxx -lgmp -o /tmp/yam441-scan
/tmp/yam441-scan /tmp/yam441-norm.txt 5 131000000000
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The prime scan can be split into consecutive half-open subintervals. Expected terminal count for the whole interval is `done 131000000000 1333807217` with no `hit` lines. Positive control: an input equal to the unpeeled B on [490,496) detects 491 exactly once; the peeled input detects no divisor there. The arithmetic replay uses Python 3.12.16 and GCC 14.2/GMP. The Lean/Mathlib 4.36 module checks the general resultant split, transfer of depth one from a congruent product, primality of 761671, the root arithmetic, the 441 modular inverses, and the Horner residue. Ordinary verifier passed 4,206 jobs, both kernel replays, import/axiom audit and eight unit tests. The computed polynomial gcds, exact matrix norms, sieve, and conductor parity assembly are separate executable and paper checks, not a Lean endpoint.

The pointwise obligation remains to force a surviving odd row at every hard degree. A useful next test is to separate actual conductor pairs by an exact gcd or a modular certificate of its support and then apply a nonconstant family of signed quotient tests, rather than extrapolate this one degree or raise its cutoff indefinitely.

## Lean verification status

`Yamamura.Research.ExplicitAboveDegreePrime` compiles under Lean 4.36 and is kernel-checked: the general resultant factorization, exact depth-one transfer at the prime 761671, primality, modular denominator inverses, and exact Horner residues. Registered as graph node `explicit-above-degree-prime-input`. The full norm assembly, the 131-billion companion audit, and uniform selection remain unformalized.
