# A full exact lower-prime witness at the third conductor-189 control

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7575307091)), #504, #518, #520, #521. Mathematical research. The prior #504 established that the **relative β sign** from this below-degree station is +1. That does not make the rational discriminant square locally. This note checks every conductor and the first nonzero digit at this same prime.

At the actual odd square n=15309²=234365481 in strict Q3, let p=18584749 and z=3165781. We have p prime, p≤n<p², p∤n, and z of exact order 189. Set A=pF_n, G=(X^n−1)/(X−1), m=⌊n/p⌋=12 and H(X)=Σ_(j=1)^m X^(j−1)/j in F_p[X]. Only the multiples of p survive in the reduction of A, so A=(XH(X))^p modulo p. G is separable and excludes X=0. The computation reduces X^n−1 modulo H and takes the Euclidean gcd; H(1)=6698424≠0 and the resulting monic gcd is exactly X−3165781. Thus **there is only one possible positive-valuation derivative root across all conductors**, including nonsplit orbits. The stationary root has a simple lift as a root of G. Since A′=pG, evaluating A at the integer representative z gives its value at that lift modulo p² (indeed A′ is divisible by p as a polynomial).

## The remaining digit

Write n=mp+r (r=11348493), and S_t=Σ_(j=1)^t z^j/j in F_p. Splitting reciprocals by k modulo p gives the following exact expression in Z/p²:
```
A(z) =
 p + Σ_(j=1)^m z^(jp)/j
 + p [ S_(p−1) Σ_(b=0)^(m−1) z^(bp) + z^(mp) S_r ].
```
The two S values are 12306857 and 8230554. A forward reciprocal recurrence and an independent backward block reciprocal product give both values exactly. The upper contribution including p is 155580051837867 modulo p²; the lower bracket is 13552466 modulo p. Consequently **A(z)/p ≡ 3339100 mod p**, hence the lift has exact valuation one. The remaining lifts are units, so v_p(Res(G,A))=1; equivalently only the normalized conductor-189 norm has positive valuation at p.

Since the leading coefficient of F_n is 1/n, the discriminant is sign·n·Res(G,F_n). At this prime,
`v_p(disc(F_n)) = 1 − (n−1) = −234365479`,
an odd integer. Scaling to the integral polynomial D·F_n with D=lcm(1,…,n) gives valuation n, also odd. This proves nonsquareness of the actual rational discriminant at this one degree. It does **not** give an above-degree witness or claim that this is the first ordinary local witness for the degree. The signed above-degree cross-cancellation question and the uniform pointwise witness remain open.

Replay `node Yamamura/Research/check_189_third_degree_below_prime.js`. The trial primality check is exhaustive through sqrt(p), the only all-conductor polynomial arithmetic has degree at most 11, and the two digit computations each cover the full p−1 reciprocal residues; no 234-million-term array is needed. Lean/cache/tests/repository verifier NOT RUN. First formal step: lift the degree-11 mask and one-p-digit block identity to the repository discriminant statement without a change to the target.
