# Exhaustive rank-two certificates in deeper strict-Q3 blocks

Refs #1, #610, #614 and #638. Exploration; no fixed target, final result, active route or verifier changes.

**Finite result.** For every odd square degree \(n=s^2\) in strict Q3 with dyadic index \(K=69,70,71,72,73\), the actual cyclotomic resultant packets at conductors dividing \(s\) and at the complementary conductors have rank two in their rational valuation-parity rows at primes **above 1699**. Therefore the full discriminant has an odd valuation at a rational prime above 1699. The two independent packet rows need not both have nonzero full-product parity. This is exhaustive over the stated blocks, not a sampled density result. It does not identify a particular large prime for each degree or give an all-degree theorem.

| \(K\) | first odd root | last odd root | odd-square degrees |
|---:|---:|---:|---:|
|69|29756406295|32140592217|1192092962|
|70|42081913349|45453661417|1685874035|
|71|59512812589|64281184435|2384185924|
|72|84163826699|90907322833|3371748068|
|73|119025625177|128562368871|4768371848|
| | | total |13402272837|

## What the certificate says

Use \(S_m=(X^m-1)/(X-1)\), \(L_n=\operatorname{lcm}(1,\ldots,n)\), \(A=\operatorname{Res}(S_s,L_nF_n)\), \(J=\operatorname{Res}(S_n,L_nF_n)\), \(B=J/A\). Then \((A,J)\) and \((A,B)\) have the same binary parity rank. At an actual depth-3 Band-2 probe \(p\equiv3\bmod8\), the normalized reduction of \(p^3 F_n\) is \((X+X^2/2)^{p^3}\). Resultant multiplicativity, \(S_m(0)=1\), and swapping the resultants show that the character of each nonzero normalized packet \(m=s,n\) equals
\[
 \chi_p\big((1-(-2)^m)/3\big).
\]
The scale factors \(2^{1-m}\) and \((L_n/p^3)^{m-1}\) are squares. This uses polynomial resultants with multiplicity, so the argument does not require the degree to be coprime to the probe. If the full normalized residue vanishes, erase that probe. If it is nonzero then the lower residue is also nonzero, since \(s\mid n\). This certifies \(J\ne0\) and the packet resultants are positive by complex conjugation. Both are odd integers because the leading normalized reduction at 2 is one monomial. The discriminant differs from \(J\) by a rational square.

At each probe, the measured two row coordinates are linear functions over \(\mathbb F_2\) of the rational-prime valuations. Let the nuisance columns be the Legendre bits of the 265 odd primes through 1699. A binary sum of probe rows eliminating all those columns and touching no singular row is supported only by true valuations at primes above the cutoff. The checker demands that each of the three nonzero binary functionals on the two packet coordinates is attained on some such sum. Equivalently the outside span has dimension two; in particular at least one outside valuation is odd in \(J\).

## Exhaustive implementation

Adapt #614's 64-lane periodic patterns to the higher blocks and cutoff. Each accepted probe is certified by trial division; its order and zero period are checked exactly. The pocket \(7\cdot2^K/12<p^3\le3\cdot2^K/4\) puts every root in the actual Band 2. Gaussian-free selection only requires \(p\equiv3\bmod8\) (no assumption on independence or prime factors of its order). Grow the panel until 72 exact annihilating dependencies have been found; verify each one against the nuisance rows. Sort masks by weight. A failed static lane is never declared a mathematical failure until the checker independently eliminates all actual surviving rows with and without the two packet columns; rank increase 2 is the exact fallback criterion. The explicit scan keeps 128-bit degree and pocket arithmetic. Independent direct Euler-rank evaluations on a sparse schedule and the separate Python replay validate the patterns, representative singular rows, and resultant identities; neither replaces the full scan.

Both exhaustive commands exited zero, with 13,402,272,837 successes, no misses, 674,059 successful degrees with at least one erased probe, and no unresolved static lane needing fallback. The independent replay gives 145 sampled rank checks, 65 including an erased probe, 1,160 direct small resultant comparisons, and 12 dense source-resultant controls. Five deliberately erased valid static masks are checked independently with rank two recovered from surviving rows.

Lean checks the odd endpoints, exclusion of the adjacent odd roots, total degree count and the three-functional obstruction for a binary line. The full scan is external exact C++; it is not a kernel proof of those billions of rows or of the final conjecture.

    g++ -O3 -std=c++17 -fopenmp Yamamura/Research/check_packed_q3_deeper.cpp -o /tmp/packed-q3-deeper
    OMP_NUM_THREADS=8 /tmp/packed-q3-deeper 69 72 1699
    OMP_NUM_THREADS=4 /tmp/packed-q3-deeper 73 73 1699
    python3 Yamamura/Research/check_packed_q3_deeper_replay.py 69 73
    python3 scripts/verify.py

First unresolved goal: an odd-valuation or nonsquare-unit witness at every prescribed strict-Q3 degree outside the finite range. An extension of the scan, by itself, cannot discharge that universal quantifier.



## Lean verification status

`Yamamura.Research.PackedQ3Deeper` compiles under Lean 4.36 and is kernel-checked: odd endpoints, adjacent-root exclusion windows, exact per-block odd-square counts totalling 13,402,272,837, and the three-functional binary-line obstruction. Registered as graph node `packed-q3-deeper-input`. The external scan rows and resultant identities remain unformalized.
