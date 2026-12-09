# Complete all degrees with nontrivial squarefree kernel at most 100000

Refs #1 (target/exploration), #19/#16 (first-band identity), #28/#34 (uniform asymptotic small-kernel exclusion), #149 (explicit large-degree threshold for d<=6000), #151 (formalization), #143/#117 (Galois reduction). Primary role: mathematical research. No change to the fixed target, proof graph or active route.

## Exact theorem candidate

For every positive integer n with squarefree kernel d satisfying 1<d<=100000 (n=d t^2), the discriminant of F_n is nonsquare. In particular the published Galois containment yields the corresponding instances of Yamamura's conjecture (the small degrees are already classical / #147; #143 gives a checked bridge for n>=12). There is **no upper bound on n** in this statement. For n not congruent to 1 mod 4 use the published Proposition 1; below restrict to n=1 mod 4, so d is odd, squarefree, d=1 mod 4, and d>=5.

The new delta is a complete effective range, including the entire finite gap, rather than asymptotic density or a bound with an unspecified starting point. The finite interval computation extends far beyond a direct sweep: 2^23 <= n < 2^2800, and simultaneously treats all 20,259 eligible d. GRH is not assumed. This is a mathematical/computational proof candidate, not a Lean-verified theorem.

## 1. Local first-band lemma (including p dividing t)

Write G_n=F_n'=sum_{j=0}^{n-1} X^j. For n=1 mod 4 the discriminant is n Res(G_n,F_n), since lc(F_n)=1/n and the discriminant sign is positive. Let p be an odd prime and q=p^e with e>=1, q<=n<2q. Then q is the largest power of p at most n. The only index j between 1 and n divisible by q is q. Therefore q F_n is p-integral, and reduces exactly to X^q mod p. Since G_n is monic with constant coefficient 1, Res(G_n,q F_n) reduces to 1 mod p, regardless of whether G_n has repeated roots mod p. The discriminant is n q^{-(n-1)} Res(G_n,q F_n). The middle factor is a rational square and the resultant is a square unit in Q_p by odd-prime Hensel lifting. Thus

    [disc(F_n)] = [n] = [d] in Q_p^*/Q_p^{*2}.

In particular (d/p)=-1 is a certificate in this band **even when p divides t**. This is the first-band identity of #19, reused here rather than claimed as new. If p divides d then the local class has odd valuation, also a witness; the large finite check uses only the simpler nonresidue condition.

## 2. Exact analytic tail

Use Bennett, Martin, O'Bryant and Rechnitzer, *Explicit bounds for primes in arithmetic progressions*, Illinois J. Math. 62 (2018), Theorem 1.2 with (1.10),(1.11), pp. 4–5 in arXiv:1802.00085v3 (https://arxiv.org/pdf/1802.00085). For every modulus 3<=d<=100000, reduced residue a and y>=8e9, their theorem implies

    |theta(y;d,a)-y/phi(d)| < y/(160 log y).

The uniform constant 1/160 is deliberately used over the full range (the better 1/840 for d<=10000 is unnecessary). A reduced residue a with Jacobi(a/d)=-1 exists by CRT: prescribe a nonresidue at one prime divisor of d and 1 at all others. For x=n/2, n>=2^2800, one has x>=2^2799>8e9 and

    160 log x > 160 * 2799 * (56/81) > 3*100000 >= 3 phi(d).

The elementary lower bound log 2>56/81 follows by retaining the first two terms of 2 atanh(1/3). All threshold inequalities are exact integer comparisons in the checker. Subtract the two bounds at x and 2x to obtain

    theta(2x;d,a)-theta(x;d,a)
      > x/phi(d) - 3x/(160 log x) > 0.

Hence some prime p in (n/2,n] has (p/d)=-1. By d=1 mod 4 and reciprocity, (d/p)=-1. Section 1 with e=1 proves the claim for the entire analytic tail, with no GRH or Siegel-zero exclusion assumption. This is an application of the published explicit theorem, not a new prime distribution theorem.

## 3. Finite interval compression

Let k=21,...,2797 and a=4,5,6,7. The half-open blocks

    I_(k,a) = [a*2^k, (a+1)*2^k)

partition [2^23,2^2800). For any prime power q=p^e satisfying

    q <= a*2^k,       2q >= (a+1)*2^k,

every integer n in that block satisfies q<=n<2q. It suffices, for each eligible d and every block, to exhibit at least one such q with (d/p)=-1. This yields an interval certificate for all n=d t^2 in that block at once, without enumerating t or n. Endpoint equality at 2q is safe because the block's upper end is excluded.

For each odd prime p<=20000, use the sieve of Eratosthenes, and construct its exact nonresidue bitmask on all eligible d. Number bit j by d=4j+1. The mask is periodic modulo p in j; first mark the nonzero squares by the representatives 1,...,(p-1)/2, remove zero, then form a p-bit pattern V. Repeat the pattern exactly by multiplying V by (2^(p h)-1)/(2^p-1), h=ceil(J/p), where J is the number of j positions. The geometric sum has disjoint shifts so no carries can occur. Intersect with the squarefree mask (sieve multiples of every prime square <=100000). For each q=p,p^2,...<2^2800, OR this mask into every block satisfying the two exact inequalities above. If b=floor(log_2 q), only k=b-2,b-1 can qualify because the lower endpoint is in [q,2q). Missing any block by this optimization could only reduce coverage, never manufacture it.

The checker asserts that every block's final bitmask equals the full eligible-kernel mask. Hence the result covers **225,036,972 kernel/block pairs** (20,259 times 11,108; includes blocks which have no particular d t^2, harmless), with no misses. The proof uses integer bit operations, modular arithmetic and certified exhaustive sieve bounds, no floating-point comparisons or probabilistic primality tests.

For n<2^23, an independent direct finite sweep checks every nonsquare n=1 mod 4, irrespective of kernel: search backwards among sieve primes p<=n with 2p>n, and accept p=n (odd valuation) or Euler's criterion (n/p)=-1. There are no misses. This overlaps #19's smaller-degree results intentionally, making the finite checker self-contained.

## 4. Reproduction

    python3 Yamamura/Research/check_explicit_small_kernel.py

Python 3.13.5, standard library only. Local run of the identical script:

    large: kernels 20259 primes 2261 powers 514951 assignments 1536504 blocks 11108 Euler audits 162072
    small: nonsquares 2095704 prime trials 4823939 max trials 34
    PASS; seconds 10.585609250000005

/usr/bin/time -v: wall 11.54 seconds, peak RSS 152324 KiB, exit 0. The large run enumerates every power in the stated scope (some do not participate in any assignment), and independently compares the periodic nonresidue mask to Euler's criterion for all 20,259 kernels at eight distinct primes, including zero cases. Earlier separate large/small runs also passed. No claim that this proves any case with d=1, or all d>100000; the small finite sweep does certify those nonsquare degrees below 2^23 regardless of d.

## 5. Verification and handoff

Lean/lake/elan absent in the local environment; repository cache/tests/verifier NOT RUN. First formal goal: a verified finite interval-cover checker (the two endpoint inequalities imply q<=n<2q, and a set bit must arise from a prime-power witness with a negative Legendre symbol), then reuse the first-band squareclass proof and published PNT inequality as an explicit external obligation. No formal graph declaration or linked status is claimed. Reproduce with the command above, then lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. The analytic theorem and its transfer are not kernel checked here.

The pointwise obstruction is now reduced, for nonsquare degrees, to d>100000; in the square case d=1, first-band witnesses are intrinsically impossible. Extending the interval method to larger d would require the larger-modulus analytic threshold and a more memory-efficient bitset cover; it cannot by itself handle d=1. A different arithmetic/global argument remains essential for odd square degrees (particularly the third dyadic quarter). No claim of full solution or literature priority.
