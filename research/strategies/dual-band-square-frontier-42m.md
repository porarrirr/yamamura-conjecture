# Independent dual-band square-degree frontier

Role: refutation research; target/exploration, refs #1, #93, #151, #202, #213. Scope comment #issuecomment-7541758923. No Target/Result/graph/route edits. 

## Exact finite claim and reduction

For every odd integer s in [42000003,44000001], n=s², the scan finds two distinct primes p_2 and p_3 with n/(m+1)<p_m<n/m, m=2,3, and the normalized discriminant has nonzero nonsquare residue modulo both. The mathematical reduction (cf. #93/#151/#202) is as follows. Put G=1+X+...+X^(n-1), H_m=sum_{i=1}^m X^i/i. The derivative of F_n is G, and D=(-1)^(n(n-1)/2)n Res(G,F_n). As n is an odd square the sign and n are squares. Because p²>n in the tested interval, p F_n reduces to H_m(X)^p. Hence p^(n-1) Res(G,F_n) is p-integral and its residue is Res(G,H_m)^p; Frobenius is the identity on F_p. The multiplier p^(n-1) is a square. Reversing the resultant and extracting the leading coefficient of H_m only introduces squares, since n-1 is even. The root 0 contributes G(0)=1.

For m=2 the other root is -2, giving G(-2)=(2^n+1)/3 and character (3(2^n+1)/p). For m=3 use A=F_p[X]/(X²+(3/2)X+3), with X represented by x. Let h=-3/2, and let x^n-1=a+b x. Its multiplication determinant is N=a²+h ab+3b², by the relation x²=h x-3. The determinant of multiplication by x-1 is 11/2, nonzero for p>13. The geometric sum has norm N/(11/2), whose character equals that of 22N. This calculation works both for split and inert quadratic factors and does not assume N nonzero. A zero is counted, not used as evidence. The full-exponent implementation uses binary powering in this quadratic algebra, not the short-offset Lucas formula. No new universal prime-existence theorem is asserted.

## Exact replay

GCC 14.2.0 (Debian 14.2.0-19); Python 3.13.5, SymPy 1.14.0. Compile and run from repository root:

    g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/dual_band_square.cpp -o /tmp/dual_band_square
    /tmp/dual_band_square 42000003 42200001
    /tmp/dual_band_square 42200003 44000001
    python3 Yamamura/Research/check_dual_band_square.py /tmp/dual_band_square

First scan (3.16 s, 1536 KiB peak): 100000 successes per band; 198723 and 200116 prime trials; zeros=0 for both; max offsets 1823 and 2248; max trials 18 and 23.
Second scan (25.77 s, 1408 KiB peak): 900000 successes per band; 1795445 and 1802631 prime trials; zeros=0 for both; max offsets 1627 and 2524; max trials 19 and 21. No misses in either run. Total 1000000 new degrees and two witnesses per degree. Independent controls (4.16 s, 129792 KiB): 34 full finite-field resultants (two singular), 840 independent short-offset comparisons including SymPy primality checks; all PASS.

All arithmetic is exact modular arithmetic using uint128 multiplication and bounded residue addition. The seven deterministic 64-bit Miller–Rabin bases are used with the external deterministic range bound; this bound and the individual prime certificates have not been kernel-checked. The small independent controls deliberately retain singular residues. No dyadic skip, fixed small-prime fallback or cross-band fallback in either scan. The interval stops at 44000001; no claim about all larger degrees or any untested gap.

## Handoff / remaining obligation

Lean, Lake, Elan absent in the execution environment. Lean/cache/repository tests/verifier NOT RUN. Source transcribed into the draft branch; remote fresh-checkout replay not run. First unresolved formal obligation: instantiate #202's normalized resultant bridge for the quadratic algebra multiplication determinant, then build chunked primality and character certificates for the stated interval. Next replay commands above; in pinned Lean 4.36.0 environment run lake exe cache get, python3 -m unittest discover -s tests, and python3 scripts/verify.py. Universal pointwise witness existence (or another global proof) is still open; two successful bands over a finite interval do not imply it.