# Complete strict-Q3 blocks 74–75 beyond prime 1999

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7620817499)), #610, #614, #640. This is an exhaustive finite certificate using the packed dual-mask method of #640, with no claim of an unbounded selector. Let \(n=s^2\) for odd \(s\), \(N=2^K\), and \(3N/2\le n<7N/4\).

| \(K\) | first odd \(s\) | last odd \(s\) | count |
|---:|---:|---:|---:|
| 74 | 168327653395 | 181814645669 | 6743496138 |
| 75 | 238051250353 | 257124737743 | 9536743696 |
| Total | | | 16280239834 |

All entries in both blocks were certified: zero misses and zero static fallbacks. The 442,814 successful degrees with at least one erased row still had a surviving rank-two certificate. The independent Python run checked 58 direct rank samples, 26 involving an erasure, 464 small resultant comparisons, and 12 dense source comparisons (12.91 s; 100,732 KiB). These two new blocks plus the earlier contiguous blocks from #610/#614/#640 total 32,560,478,697 strictly third-quartile odd squares for \(K=26,\ldots,75\); the prime cutoff 1999 is specific to the two new blocks. The exact abort-on-failure C++ replay includes both the packed scan and the scheduled direct audits.

GCC 14.2.0, eight OpenMP threads: exit 0, 322.661 s elapsed. Compact output:

    74 168327653395 181814645669 6743496138 6743496138 28727 302 72 miss 0 first_failure 0 fallback 0 erased_success 208651
    75 238051250353 257124737743 9536743696 9536743696 35567 302 72 miss 0 first_failure 0 fallback 0 erased_success 234163
    TOTAL 16280239834 16280239834 fallback 0 erased_success 442814

## Mathematical certificate

Put \(F_n(X)=1+\sum_{j=1}^n X^j/j\), \(L_n=\operatorname{lcm}(1,\ldots,n)\), \(S_m=(X^m-1)/(X-1)\), \(A=\operatorname{Res}(S_s,L_nF_n)\), and \(J=\operatorname{Res}(S_n,L_nF_n)\). These actual integer products are positive (complex conjugate pairing) and odd: modulo 2 only the unique highest 2-power denominator term survives and the resulting monomial does not vanish at a root of \(S_s\) or \(S_n\). Also \(\operatorname{disc}(F_n)\) and \(J\) differ by a rational square, by \(F_n'=S_n\), \(n\equiv1\bmod4\), and even degree \(n-1\) of the normalized resultant.

Take the primes \(p\equiv3\bmod8\) with \(7N/12<p^3\le3N/4\); the checker explicitly verifies the whole-block inequalities \(2p^3\le3N/2<7N/4<3p^3<p^4\) (the last inequality also follows from \(p>3\)). Here \(p^3F_n\bmod p=(X+X^2/2)^{p^3}\). The product against \(S_m\) has class \((1-(-2)^m)/3\), for \(m\in\{s,n\}\), including the zero case. This follows from the factorization \(X(X+2)/2\) and \(S_m(-2)=(1-(-2)^m)/3\). The reciprocal-resultant sign and scalar factors are squares because \(m-1\) is even. Replacing \(p^3\) by \(L_n\) multiplies by a unit to an even power. Thus the two row signs come from the actual \(A,J\) whenever \(1-(-2)^n\ne0\bmod p\); if this fails, we erase the entire row. The erasure occurs exactly when \(s\) is a multiple of \(\prod_{\ell^a\parallel\operatorname{ord}_p(-2)}\ell^{\lceil a/2\rceil}\).

For each retained probe prime, its sign as applied to either integer is the linear combination, over \(\mathbb F_2\), of the Legendre-character column for each rational prime weighted by its valuation parity. The prime at the probe itself has zero parity because the integer is a unit there. Every static mask used by the checker annihilates the columns of all 302 odd primes at most 1999, and is used only where none of its probes is erased. No 2-column is needed. A mask taking the \(J\)-sign to 1 therefore implies an actual odd valuation at a prime exceeding 1999 (the Lean lemma isolates this linear argument). The three mask tests on \(A,J,A J\) also detect every nonzero functional, which proves rank two in the surviving rows after quotienting by the nuisance columns. The exact fallback rebuilds base and augmented ranks from scratch if static masks leave a lane unresolved.

## Implementation and replay

The two kernels are adapted from #640. In a tile the packed probe advances its residue by \(64\bmod\operatorname{ord}_p(-2)\) with a single conditional subtraction rather than division per word. Boundary padding is periodic, and excess lanes in the last word are masked out. C++ checks direct Euler signs and reconstructs the rank again at every 524287th index and the final index of a completed block. The separate Python/FLINT replay reconstructs the prime panels and independently evaluates exact modular signs and both ranks at boundary and interior samples, including intentionally erased last-mask controls. Lean covers endpoints/counts and the algebraic implication from an annihilating finite mask, not the exhaustive C++ loop or the polynomial resultant identity.

    g++ -O3 -std=c++17 -fopenmp Yamamura/Research/check_packed_q3_next.cpp -o /tmp/packed-q3-next
    OMP_NUM_THREADS=8 /tmp/packed-q3-next 74 75 1999
    python3 Yamamura/Research/check_packed_q3_next_replay.py 74 75
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Even a complete finite range leaves the unbounded pointwise obligation unchanged.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PackedQ3Next` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.PackedQ3Next` compiles under Lean 4.36 and is kernel-checked: odd endpoints and adjacent-root exclusion windows for dyadic blocks K=74/75, exact odd-square counts totalling 16,280,239,834, the three-functional binary-line obstruction and the outside-forcing mask lemma. Registered as graph node `packed-q3-next-input`. The external scan rows remain unformalized.
