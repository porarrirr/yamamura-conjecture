# An early, content-free cancellation sieve for the actual upper norm

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7663668048), #623, #663, #796, #864, #865, #866. This is a necessary condition for a square at a prescribed prime square, not an upper bound for its actual collision integer.

## Setup and exact claim

Take a prime q≡7 mod8, n=q² in strict Q3 (3M/2<n<7M/4 with M the largest power of 2 ≤n), L=lcm(1,…,n), A=LF_n, and K_i=Q(ζ_{q^i}). Let E=Q(√−q), and use the actual projections
~~~text
a=N_{K_1/E} A(ζ_q),    b=N_{K_2/E} A(ζ_{q²}),
R=N(a),                S=N(b),                 W=RS.
~~~
The rational discriminant has squareclass W. Put c(x)=the content in the integral quadratic basis and define the #866 collision integer
~~~text
Δ = gcd(c(ā b̄ b), c(ā b̄ a)) = gcd(S c(a), R c(b)).
~~~
No assumption of content one is used.

Write u=L/M (odd), v=L/q² (a q-unit), and define two signs
~~~text
D = −(2/u),      C = (v/q) (−1/u).
~~~
If (D,C)≠(+,+), W is square, and Δ<16n+1, then **there is exactly one rational prime with an odd upper ideal valuation in E**, and it must be prime in the following short list. It must also divide S, equivalently the actual upper polynomial must have a primitive q²-th root contact mod p.

| (D,C) | Split in E | Inert in E |
|---|---|---|
| (+,−) | 6n+1 | 2n−1, 10n−1 |
| (−,+) | 4n+1, 12n+1 | 12n−1 |
| (−,−) | 10n+1 | 6n−1, 14n−1 |

In the split branch the two upper labels are both odd and their minimum depth is one. In the inert branch the single odd upper place has depth one and contributes rational depth two. **In both branches the lower layer is a unit at this prime.** Thus a square below the cutoff needs an *internal upper-layer* cancellation, not shared odd depth across the two layers. The result never treats an inert contact as a rational witness. Eliminating the row gives a useful dichotomy: W is nonsquare or Δ≥16n+1. This improves #866's small unconditional-on-content scale, which by itself can drop to 2q−1 when only the lower probe is negative. Here the coefficient dependence is in the two signs and the actual root contact, not in a fixed k list imposed independently of q.

## Upper Hilbert signs: the raw odd scalar matters

The #864 mod-8 computation on a relative q-fibre uses h(w)=w^(-2)−w² and u₀(w)=w^(-3)+w^(-1)+w, with w a primitive q²-th root; on a fibre the sums of h,u₀ vanish and the unordered h cross sum equals q. Thus the layer normalized by M at 2 gives relative norm 5 mod8. Taking the further odd degree norm to E keeps 5. For the actual A, the rational factor u occurs to an odd exponent after projection, and the monomial factor has norm 1 to E. Consequently **b≡5u at both dyadic places mod8**, not 5 in general. In particular S≡1 mod8. At q, the unique normalized leading monomial gives residue v raised to the odd degree [K₂:E]; its quadratic sign is (v/q).

Let π generate an odd power of either dyadic ideal, which exists because the imaginary quadratic class number is odd (the elementary conjugation/Hilbert 90 argument in #864). Then Nπ=2^h with h odd. The product of the two dyadic Hilbert symbols for (b,π) equals (5u,2^h)₂ = −(2/u)=D. Both probes π and π̄ have that same product; there is no q-place contribution because both b,π are units there. For τ=√−q, Nτ=q, so the dyadic product equals (5u,q)₂=(−1/u), since q≡7 mod8. The q-place symbol is (v/q) because τ is a uniformizer. By Hilbert reciprocity, the odd-place products away from q are therefore (D,D,C); they depend only on the parity of the upper ideal valuations. See [Milne, Class Field Theory](https://mathweb.ucsd.edu/~csorense/teaching/math204B_W19/Milne_CFT.pdf) for reciprocity and the local formulas.

## Why a small Δ leaves only one odd upper prime

For an odd unramified p≠q, let the labelled valuation lists of a,b in E be A_l,B_l, and let d=1 (split) or 2 (inert) be the rational residue degree there. The valuation of the contents and the displayed identity for Δ give
~~~text
v_p(Δ) = d Σ_l(A_l+B_l) − max_l{A_l,B_l}.
~~~
The maximum treats the two layers separately, including when their positive values are at the same labelled place. Let f=ord_q(p). Upper contact implies ord_{q²}(p)=f:
* If p<n, reduction of p^e F_n for p^e≤n<p^(e+1) has the nonzero-root degree at most floor(n/p^e)−1<q, ruling out an order jump by q. More precisely every stationary irreducible factor has degree at most p−2.
* If p>n and there is a jump, the whole q-child fibre X^q−y vanishes. The residue in its class r, for 1≤r≤q−1, is Σ_{j=0}^{q−1} y^j/(qj+r). Clearing denominators in the variable r gives degree at most q−2 since Σ_j y^j=0, yet the numerator is nonzero at r=0 and would have q−1 distinct roots. This excludes the jump.

Now an upper odd ideal at a split p has f odd, and every lower and upper depth is a multiple of f. Since W is square there is another odd labelled depth. Thus p^f divides Δ, and p^f≡1 mod n. At an inert p, f=2g, g odd, the upper depth is a multiple of g, and the sole-place formula gives p^g|Δ. Its prime-power cost satisfies p^g≡−1 mod n. Both costs are ≥2n−1. The costs from two distinct rational primes multiply in Δ, and (2n−1)²>16n+1 for n≥49. The nontrivial probe forces at least one prime, so precisely one supplies odd upper parity. There can still be arbitrarily many other contacts of **even** upper ideal depth; no claim is made that S is a pure prime power.

## Orientation, signs, and small prime powers

In the split case write p^f=2kn+1 with k≤7. Because 3 is never an upper contact (the degree after removing the zero root is at most one, and its only possible nonzero root is 1), k≠1 mod3. Thus k∈{2,3,5,6}. As f is odd, p≡p^f mod8; none of the four residues is 1 mod8. The identity S≡1 mod8 then makes the rational valuation even at this sole prime with an odd upper label. Both upper labels must be odd. Their product on each probe equals its rational norm character, so the full two signs become ((2/p),(q/p)), using Nπ=2^h and Nτ=q. In particular, (q/p)=(−1/p) for split p. This deals with shared labels without guessing which ideal an individual probe sees.

In the inert case p^g=2kn−1 with k≤8. The residue field norm makes the single odd ideal supply exactly the same sign pair ((2/p),(q/p)); here (q/p)=−(−1/p). The k=2 possibility is impossible because 4q²−1=(2q−1)(2q+1), two coprime integers greater than 1. The k=4,8 branches give both signs positive, which is out of scope.

Finally the remaining early costs cannot be higher powers. In the split branch with f>1, q∤p−1 (otherwise f=1) and p−1|2k, hence p≤2k+1≤13. In the inert branch with g>1, q∤p+1 (otherwise f=2) and p+1|2k, hence p≤2k−1≤13. Such p are below n, so the actual capacity gives f≤p−2 (or 2g≤p−2). The short list of integral trial values for n, independently enumerated in the script, contains no integer squares. The table therefore lists primes, not just prime powers. Since p≥2n−1 and p²>16n+1, we have v_p(Δ)=1. In the split branch the two upper depths are positive, so the sum-minus-maximum formula forces the two lower depths to be zero and the smaller upper depth to be one. In the inert branch it reads max(A,B)+2min(A,B)=1 with B>0, so the upper depth is one and the lower is zero.

## Exact checks and limitation

The exact script evaluates the two raw signs for q=7,79,167,223,239,463,647,887. In the five nontrivially marked cases 79,239,463,647,887 it eliminates all 15 early candidates: 13 composite, and the prime candidates 74891 and 571211 have gcd 1 with the actual upper polynomial. Two exact finite-field gcd routes agree. Therefore a square would require Δ≥16q²+1 in each of those five cases; this does not assert that their actual Δ attains the bound or certify a new solved degree.

The Lean module checks the cost comparison, even split label algebra, table, raw upper norm mod8, and finite exclusion arithmetic. The local-field steps are written arguments. Replay with Python 3.12 and python-flint 0.9.0:
~~~sh
python3 Yamamura/Research/check_upper_dyadic_collision_floor.py
lake env lean Yamamura/Research/UpperDyadicCollisionFloor.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py --report /tmp/upper-dyadic-imports.json
~~~
First unresolved: bound the actual collision integer or separate its large odd sites for every prescribed q, and find an additional selector when both upper signs are trivial. The sieve does not dispose of all possible large-prime or even-depth contributions.
