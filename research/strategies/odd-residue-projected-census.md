# Project an actual local valuation to its odd-residue-degree sector

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7575878268)), #187, #253, #522. Exploration, unchanged target and verification files. Earlier work already uses the residue-degree divisibility of individual conductor valuations. This applies it as an **exact census projection**, keeping the original harmonic numerator and allowing additional prime classes.

## General projection

Let n be odd, p∤n and A=p^eF_n a p-integral normalization (e=0 at p>n). Define
```
N = product over primes ell|n with ord_ell(p) odd of ell^v_ell(n).
```
For a root of order d|n the size of its geometric Frobenius orbit is ord_d(p). The reduction kernel from (Z/ell^a Z)^× to (Z/ell Z)^× has odd order ell^(a−1), so ord_(ell^a)(p) is odd exactly when ord_ell(p) is odd. The lcm over prime powers gives: **the odd-degree orbits are exactly the nonidentity points of μ_N**. The roots lift uniquely to unramified roots of unity; A has equal integral valuation at the Frobenius conjugates. All omitted orbits therefore contribute an even signed valuation, independent of depth. Since the scaling exponent e(n−1) is even and n is a p-unit,
```
v_p(disc(F_n)) ≡ v_p(Res(G_N,A))  (mod 2).
```
In particular, if the projected stationary count is odd and each retained station has depth one, the **actual full discriminant** has odd valuation. One need not compute the depth of any omitted station. The exact valuation is not given unless there is no omitted sector. N=1 means even valuation only, not a square local unit.

## Streaming implementation and controls

For n=3^a·7^b remove 3^a if p≡2 mod 3, and remove 7^b if p has even order mod 7. The binomial index census covers G_N, while each harmonic column still goes all the way to the *original* n. The C++ checker supports p>n, including the newly allowed even-order class at 7 with p≡1 mod3 and the p≡2 mod3 split-7 case. If the retained 7-sector instead needs a cubic base, the implementation currently needs p≡1 mod3 for its binomial construction; the projection theorem has no such restriction.

The independent exact polynomial replay checks 13 actual projected odd-valuation examples, including strict-Q3 n=21²=441 at p=491 (retained N=49, root 176, order 49, digit 29), and n=63²=3969 at p=64153 (N=81, root 13917, order 27, digit 56756). These p are outside the corresponding old census's residue-class constraints. At the known n=21,p=41 collision from #187, the full polynomial gcd has degree 2, an even orbit, and the projection has N=1 and empty mask. This is a real discarded sector, not just a synthetic accounting example. Depth-one digits are independently computed by full modular Horner, not by the streamed fold.

```sh
g++ -std=c++20 -O3 Yamamura/Research/check_projected_37_stationary.cpp -o /tmp/check-projected
/tmp/check-projected
/tmp/check-projected 441 491
node Yamamura/Research/check_projected_37_stationary_small.js
```

The inherited C++ regression runs 311 exact direct-mask comparisons and reproduces both #518 primes and the #522 n=26040609 witness. Additional large-degree candidates are tracked separately. Lean/cache/tests/full verifier NOT RUN. First formal goal: odd-order unramified prime-power lifting and the valuation projection. No witness-existence theorem is claimed.
