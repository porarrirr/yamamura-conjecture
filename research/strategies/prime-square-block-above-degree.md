# Above-degree odd valuation rank in the entire prime-square block $k=25$

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7594128579)), #312, #582, #585, #589 and #593. Base ``00c744462ecc6345bdaab4d24841d3acf07b9029``. The underlying dual method is prior. The new scope is a complete strict-Q3 block of prime squares, without an odd-part restriction, a joint exact shortlist for both actual factors, and separately located above-degree depth-one primes using a logarithmic-derivative fold.

## 1. Exact, all-prime support budget

For each odd prime $q$, let $n=q^2$, $L=\operatorname{lcm}(1,\ldots,n)$, $U=\operatorname{Res}(\Phi_q,L F_n)$ and $V=\operatorname{Res}(\Phi_{q^2},L F_n)$. Their product has the discriminant squareclass: for odd squares the standard resultant prefactor and the scaling by $L^{n-1}$ are squares. Both resultants are positive by complex conjugation on the primitive roots (the nonzero probe residues below also certify nonvanishing).

For a prime $p\le n$, write $b=\lfloor n/p^e\rfloor<p$ where $p^e\le n<p^{e+1}$. The reduction of the cleared polynomial is a scalar times $\left(\sum_{j=1}^b X^j/j\right)^{p^e}$. Thus an actual odd valuation in one of the factors requires a nonzero harmonic root of the right order (precomposing by Frobenius preserves this order). The exceptional $p=q$ has $b=1$, so no root; the same holds for 2. For $p\ne q$, the local residue degree is $\operatorname{ord}_{q^s}(p)$ for conductor $q^s$, $s=1,2$; the rational norm valuation is this degree times an integer, hence the required order must be odd.

Let $h=\operatorname{ord}_q(p)$. A primitive lower root has degree $h<b$; an upper root has degree $h$ or $qh$, and $b\le q$, so only $h$ is possible. Thus every candidate satisfies $p\ge h+2$ and $p(h+1)\le n$. For each odd $h\mid q-1$, enumerate the $\varphi(h)$ exact order-$h$ classes $a\bmod q$. The lower candidates are $p=a+tq$ within the stated inequalities; for the upper factor the unique lift $y\bmod q^2$ satisfying $y^h=1$ is
$
 y=a-q\,\frac{a^h-1}{q}(h a^{h-1})^{-1}\pmod{q^2}.
$
Since $p<n$, this leaves at most one upper candidate for each $a$. Before primality and the true leading-digit filter, the total number of integer candidate pairs is bounded by $q\tau(u)+2u$, where $u$ is the odd part of $q-1$: the lower list for each class has at most $1+q/(h+1)$ integers, and $\sum_{h\mid u}\varphi(h)=u$. This does not require enumerating all $p\le q^2$.

Put $P=H_b/X$. The lower test detects a degree increase from $\gcd(P,X-1)$ to $\gcd(P,X^q-1)$, the upper from $\gcd(P,X^q-1)$ to $\gcd(P,X^{q^2}-1)$. These powers are separable since $p\ne q$, so this is exact for singularity. We conservatively retain every singular prime, not just known odd valuations. The checker uses ordinary FLINT polynomial gcd against the sparse lower polynomial in large bands, binary modular powering in small bands, and separately tests actual pointwise orders and irreducible factors in 20 small prime-square controls.

## 2. Exact two-column dual above the degree

In each aligned Band-2 probe $p$ chosen prime, put $a=-2\bmod p$ and $x=a^q$. The true unit signs of $U,V$ are
$
 \chi_p((x-1)/(a-1)),\qquad \chi_p((x^q-1)/(x-1)).
$
Indeed $H_2=X(X+2)/2$ and Frobenius permutes roots of each odd cyclotomic order. The product of the root monomials is 1; scalar normalizations have even degree. Every probe is required to have all three differences nonzero.

For each degree, pair both measured columns with two binary masks of probes. Each mask annihilates the entire union of the low support lists, and the two masks evaluate to the two respective standard basis rows on the measured columns. Multiplicativity of the Legendre symbol makes this the corresponding dual evaluation on the actual prime-valuation parity vectors. Since the masks kill every possible coordinate at $p\le n$, the two columns restricted to $p>n$ are independent. This proves the existence of at least two distinct above-degree prime rows, and of at least one whose full discriminant valuation is odd; it does not assert that both rows are odd in the product. In Lean, the finite lists' residue fingerprints and weighted independence implication are checked; the arithmetic determination of the low support is a separate exact replay.

**Result:** every one of the **62** strict-Q3 prime squares in dyadic block $k=25$, $50,452,609\le n\le58,507,201$, has this rank two. There were **138,832 lower and 17 upper prime/harmonic tests**, retaining 34 possible lower positions in total and no upper positions. The executable checks all 62 prime roots, and the Lean table checks both dual masks for every root (124). This is a whole block, not a density statement or a generic result at arbitrary $q$.

## 3. Located depth-one witnesses via a logarithmic-derivative fold

For $p>q^2$ with $q\mid p-1$ but $q^2\nmid p-1$, use the class fold modulo $X^q-1$ at precision $p$ or $p^2$. Define $D(Y)=\prod_{j=0}^{q-1}(Y+j)$. For $1\le a\le q$,
$
 \sum_{j=0}^{q-1}\frac1{a+jq}=\frac{D'(a/q)}{qD(a/q)}.
$
The denominators are units at both precisions, and the class represented by $a=q$ gets the additional constant 1. Product-tree multipoint evaluation and batch inversion compute the entire fold; a separate C++ dense Horner and accumulation recomputes the value and every class coefficient at $p^2$. A unique lower $\Phi_q$ root modulo $p$, with lifted value a nonzero multiple of $p\bmod p^2$, gives lower norm valuation one. At an upper root, $Y=X^q$ lies in $\mathbb F_p$, and the residual extension in $X$ has degree $q$; the $q$ classes are independent. In particular the constant coordinate must vanish. Its cleared polynomial is $q+H_q(Y)$, whose gcd with $\Phi_q$ is checked to be 1. Hence the upper valuation is zero and the full discriminant has valuation exactly one.

Here are two located primes inside the complete block, verified independently:

| $q$ | $p>q^2$ | only lower root mod $p$ | lift mod $p^2$ | harmonic value mod $p^2$ |
|---:|---:|---:|---:|---:|
| 7193 | 55716979 | 13054069 | 518370281821797 | 1945636460944168 |
| 7451 | 58609567 | 50441 | 1833888662715081 | 74005889983931 |

Further exact replays at $q=227,331,1277,1783$ are also supplied; $q=331$ is a known independent control from #570. We make no first-coverage claim.

```sh
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 Yamamura/Research/check_prime_square_block_above.py --block 25 --jobs 6 --controls
g++ -std=c++17 -O3 Yamamura/Research/check_prime_square_explicit.cpp -o /tmp/check-prime-square
python3 Yamamura/Research/check_prime_square_block_above.py --explicit-only --dense-binary /tmp/check-prime-square
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The group-theoretic endpoint, prime-adic norm reduction and actual low-support enumeration are not formalized by these mask checks. The pointwise remaining obligation is to guarantee the two measured signs (or a single negative full row) after quotienting low support for any specified degree, not merely after a finite block search.



Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PrimeSquareBlockDual` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.PrimeSquareBlockDual` compiles under Lean 4.36 and is kernel-checked: the dual-mask rank implication forcing above-degree independent rows, shortlist pressure bounds, upper relative split, and the ring logarithmic-derivative identity behind the multipoint fold. Registered as graph node `prime-square-block-dual-input`. The actual norm linkage and exhaustive low-support scan remain unformalized.
