# Pointwise torsion exclusion across growing harmonic bands below the root

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#597](https://github.com/porarrirr/yamamura-conjecture/pull/597),
[#603](https://github.com/porarrirr/yamamura-conjecture/pull/603).
The question is what happens to the fixed-band bound of #603 when
the harmonic digit grows as large as p−1. This controls zeros and
leading valuations, not signs. It applies to the strict third binary
quartile but does not require its dyadic inequalities.

## Full local quantity

Fix odd s>1, n=s², and a probe prime p∤s. For p≤n put
e=floor(log_p n) and b=floor(n/p^e); thus 1≤b<p. As in
[Cullinan–Gajek-Leonard, equations (1)–(2)](https://math.colgate.edu/~integers/z39/z39.pdf)
and #603, since F_n'=S_n and s²≡1 mod 8, the actual p-integral
normalization is
\[
 U_{p,n}=p^{e(n-1)}\operatorname{disc}(F_n)/n
 \equiv b^{1-n}\prod_{K_b(\alpha)=0} S_n(\alpha)\pmod p,\qquad
 K_b(X)=b\sum_{j=1}^{b}X^{j-1}/j.
\]
Indeed p^e F_n reduces to X^(p^e) K_b(X^(p^e))/b; raising to p^e
permutes the nontrivial n-th roots, whose product is 1. Reversing
the resultant has positive sign since n−1 is even. The factor b^(1−n)
is a nonzero square. A zero of U requires a common harmonic root
α with order d>1 dividing n, as K_b(0)≠0 and S_n(1)=n≠0.
If this root has residue degree f≤b−1, then d|p^f−1.
There is no requirement on splitting or multiplicity of K_b.
For every nonzero U, the full rational discriminant has the **exact
even valuation** v_p(disc(F_n))=−e(n−1). A nonzero nonsquare unit,
when it occurs, proves nonsquareness of the discriminant.

## Prime-power sector bound without a fixed band

Let m=ell^a>1 be an odd prime power dividing s². Only consider
probes X≤p<2X and p∤s with b−1≤B. Call an m-sector zero one
whose root order is divisible by m. Every such p lies in a
subgroup of order f0=ord_m(p)≤B of the cyclic unit group mod m,
and f0 divides φ(m).

Fix an eligible f0 and let M be its number of primes. For any integer
t≥1, the products of t distinct such primes are distinct as integers
by unique factorization. Their residues belong to the *same* cyclic
subgroup, with f0 possible residues. Every residue has at most
floor((2X)^t/m)+1 lifts in the product range, yielding the exact box:
\[
 \binom Mt\le f_0\bigl(\lfloor(2X)^t/m\rfloor+1\bigr).
\]
In particular M≤1+sqrt(2 f0(1+4X²/m)) for t=2. A one-prime
count gives M≤f0(1+2X/m). Therefore the number of exceptional
rational primes in the m-sector is at most a constant times
\[
 \tau(\varphi(m))\min\{B(1+X/m),\ 1+\sqrt{B(1+X^2/m)}\}.
\tag{1}
\]
Use t>2 when useful; from the exact box, M≤t−1+
(t! f0(1+(2X)^t/m))^(1/t). This differs from #597's fixed narrow
above-root Stepanov argument: it uses only the growing harmonic
degree itself, and can be applied without a bound on the tail size.
No independence assumptions about factors of K_b are made.

## Every polynomial-size interval below a prime root

Let s=q be prime. Every possible zero has d=q or q², and in
particular belongs to the m=q sector. If p<q then e≥2, and always
B≤2X. Partition an interval by whether p has depth 2 or ≥3 (endpoints
can be moved by a factor at most 2).
* For X≤sqrt(q), (1) gives O(τ(q−1)sqrt(X)), regardless of depth.
* For X≥sqrt(q) and depth≥3, B≤q²/X³, so
  B X²/q≤q/X≤X. The same O(τ(q−1)sqrt(X)) holds.
* For depth 2 with p≥q^(2/3), B≤q²/X², hence
  B X²/q≤q and B≤q. The count is O(τ(q−1)sqrt(q)).
  On any dyadic interval supporting depth 2, X≥q^(2/3)/2;
  this is O(τ(q−1) X^(3/4)).

Consequently for every fixed δ>0 and every X≥q^δ with 2X≤q,
all but O_{δ,ε}(X^(3/4+ε)) primes in [X,2X) give nonzero actual U.
The same count holds for the prime subset below q in a crossing
interval by applying the bounds only to that side. The standard
divisor bound τ(u)=O_η(u^η) for arbitrary η>0 absorbs τ(q−1)
by choosing η small compared with δ and ε (the constant accordingly
also depends on δ). For completeness, the bound follows by writing
τ(u)=prod (a+1) and absorbing all sufficiently large primes'
factors a+1 into ell^(ηa), then allocating another arbitrarily
small exponent and a fixed constant to the finitely many small primes.
The [prime number theorem](https://www.math.lsu.edu/~mahlburg/teaching/handouts/2014-7230/Selberg-ElemPNT1949.pdf)
therefore gives fraction 1−o(1) in every whole such dyadic prime
interval, **for each prescribed q**. Summing the explicit bounds
over O(log q) dyadic intervals gives O_ε(q^(1/2+ε)) zero primes over
the entire range 2≤p<q, without omitting even very small intervals.
There is also a simple exact low-end exclusion: if p^(p−2)<q, no
f≤b−1≤p−2 can support q|p^f−1.

For the q²-order sector alone the stronger O(τ(q−1)sqrt(X))
applies below q: use modulus q², with X²/q²≤1 and f0<q. It also
applies throughout q<p≤q²: here e=1 and B≤q²/X for a window
wholly on that side; because f0<q, all orders modulo q² divide q−1.
Then B(1+X²/q²)≪X. At the same above-root probes, the q-sector
one-prime count is O(q τ(q−1)). Thus every dyadic interval with
X≥q^(1+δ) has 1−o(1) actual nonzero units too. The q-order sector
in the intermediate above-root interval is not settled by this
method; #597 gives a different bound just above q. The stronger
no-exception statements of #603 in depth-2 Bands 3 and 4 remain
separate.

## Exact exclusion at fixed harmonic digits: compound norms

There is an independent upgrade from an asymptotic count to a
finite exceptional prime list when b is bounded. Fix any m0≥1 with
gcd(s²,p−1) dividing m0. A harmonic root of order dividing s² has
residue-field norm of order dividing both s² and p−1. If a
degree-f residue factor contains such a root, its norm is the
product of its f conjugates. Thus for the corresponding subset I of
the characteristic-zero harmonic roots, that product raised to m0
must reduce to 1. This works even if the full reduced K_b is not
squarefree: each residue factor is separable and the f distinct
conjugates can be chosen from the multiset of reductions of the
b−1 characteristic-zero roots, in the splitting field localized
at a prime above p.

Take L=lcm(1,...,b), β_i=Lα_i integral, and define the nonzero integer
\[
 A_{b,f,m_0}=\prod_{|I|=f}\left((\prod_{i\in I}\beta_i)^{m_0}-L^{fm_0}
ight).
\]
It is integral by symmetry and rationality, and nonzero because
every α_i has modulus strictly greater than 1. The obstruction
forces p|A (p>b makes L invertible). Since |α_i|≤b+1 and
log L≤b log b, the height bound is
log |A|=O(m0 f binomial(b−1,f) b log(2b)).
In particular, for prime root q>p, gcd(q²,p−1)=1, so every fixed
band has **no exceptions once p is sufficiently large**, independently
of q and e. Even letting b≤c log log p for any fixed
c<1/log(2), there are no zeros for large p, as the logarithm of
the product over f is O(b² 2^b log(2b))=o(log p). This is a
different statement from simply bounding the number of exceptions.
For an individual fixed f, the height is only polynomial in b.

For the absolute small-band cutoff the calculation can be made
finite and exact. At any odd p<q, p²−1 cannot contain q, so only
f≥3 needs checking (p=2 has b=1). Compute each unscaled compound
determinant det(1−wedge^f C_b), with C_b the companion matrix
of K_b, or independently via Newton power sums for products of
root subsets. For b≤7, the list is 10 determinants, 18
candidate triples (b,f,p>b), and six actual norm-one irreducible
factors with f≥3. The corresponding p and f are
(2017,3), (29,3), (193,4), (127,4), (3779,4), (43,5).
For each factor, the root order divides (p^f−1)/(p−1).
Test its prime and prime-square divisors q or q² with q>p.
There is exactly one hit: order 3500201 at (p,b,f)=(43,7,5).
But 3500201² has leading depth 8 and actual harmonic digit **1**
at p43. Consequently **Bands 1 through 7 never give zero at
any prime p below a prime root q**, without a size threshold or
restriction on depth. The exact certificate uses trial division
and verifies finite-field factor irreducibility, not a heuristic
selection of prime pairs.

## Composite roots and a bounded-support corollary

For any s, take all m=ell^a dividing s² with m≥L. The number of
multiplicative orders for each is bounded using (1); both
τ(φ(m)) and the number of such prime powers are s^o(1), uniformly
by the divisor bound. Outside
\[
 s^{o(1)}(1+\sqrt B+X\sqrt{B/L})
\tag{2}
\]
probes in a dyadic interval, no zero can have a prime-power
component at least L in its root order. In the entire depth-2 region,
(1) with m=q0 a prime divisor of arbitrary s gives the
q0-sector bound s^{o(1)} s/sqrt(q0). This is negligible compared
with X/log X even at X comparable to s^(2/3) if
q0≥s^(2/3+δ). It eliminates that sector, not the other factors
of a composite s.

There is a full growing-band corollary for a fixed number k of
distinct prime factors of s. For d≤Y, charge zeros to the
characteristic-zero auxiliary resultants Res(H_b,X₀^d−1) as
in #603. Here H_b=lcm(1,...,b) sum X₀^(i−1)/i. The integer
resultants are nonzero because the nonzero decreasing harmonic
coefficients exclude unit-circle roots: multiplying by 1−X₀
writes 1 minus a strict convex combination of X₀,...,X₀^b;
equality on the circle forces X₀=1, not a root of H_b.
Every root has absolute value at most b+1 by the monic Cauchy
bound, and the leading coefficient has logarithm O(b log(2b));
hence log abs Res≪d b log(2b). Allowing all b≤B+1 costs
O(d B² log(2B)). With p comparable to X each such nonzero integer
therefore charges at most O(d B² log(2B)/log X) prime divisors.
For d>Y at least one prime-power component exceeds Y^(1/k),
so use (2). This gives the full bound
\[
 s^{o(1)}\bigl( Y B^{2}\log(2B)/\log X+
          1+\sqrt B+X\sqrt{B/Y^{1/k}}\bigr).
\]
For example if X≥s^δ and B≤X^(1/(k+2)−δ), choose
Y=X^(k/(k+2)). Then all but O_{k,δ}(X^(1−η)) prime probes
have nonzero units, for some η>0: the small term is
≤X^(1−2δ) up to logarithms, and the large-modulus term
≤X^(1−δ/2), before absorbing s^o(1). In depth 2 this
includes any X≥s^(2(k+2)/(2k+5)+ε) below the root, for
fixed ε>0, since B≪s²/X²; pure powers give exponent 6/7
rather than assuming b is fixed. For unbounded k the last
consequence degenerates; (1)–(2) themselves remain valid.

## Product-packing boundary and actual odd valuation at the plus edge

For a prime root q and p≠q the two nontrivial rational cyclotomic
orders are q and q². In the unramified p-adic splitting field
the terms in each Frobenius orbit have equal valuation, so an
orbit contributes a multiple of its residue degree ord_d(p) to
v_p(Res(S_n,p^e F_n)). Thus **if ord_q(p) is even, the full
discriminant valuation is even**, even on the zeros: both
ord_q(p) and ord_(q²)(p) are even. The normalization contributes
the even exponent −e(n−1); n is a square. More generally the same
reason applies for odd composite s if every prime divisor of s
has even order for p (p∤s). In particular at p=2q−1 prime
the entire valuation is even; angular nonsquareness remains
possible.

At p=2q+1 prime, b=(q−1)/2 at depth 1, and p−1=2q.
The q² torus is unavailable (its residue degree is q>b−1).
So the only zero roots are nontrivial squares in F_p, the q-torsion
subgroup. There are actual strict-Q3 examples; this is not an
empty theoretical obstruction to extending the pointwise zero
exclusion above the root. For each of the following six exact
pairs, the gcd K_b with S_(q²) over F_p is a single linear factor,
with residue root r. Lift r uniquely as an n-th root modulo p²
by the ordinary Newton step, and evaluate pF_n at that lift.
The listed digit is (pF_n(lift)/p) mod p. It is nonzero, and every
other orbit contributes valuation zero after normalization, so
**the full rational discriminant valuation is 2−q², odd**.

| q | p | b | r | digit |
|---:|---:|---:|---:|---:|
| 29 | 59 | 14 | 41 | 9 |
| 41 | 83 | 20 | 70 | 15 |
| 83 | 167 | 41 | 147 | 55 |
| 113 | 227 | 56 | 136 | 105 |
| 233 | 467 | 116 | 256 | 26 |
| 239 | 479 | 119 | 105 | 259 |

At the separate strict-Q3 q=641, p=1283, the same edge gives no
zero at all: the angular representative is 803, a nonsquare mod 1283.
Thus the edge can certify by a unit rather than a valuation, and
its singular behavior cannot simply be extrapolated. These are
pointwise exact witnesses, not a theorem about existence of
safe-prime pairs or negative local classes for every specified q.
The below-root nonvanishing theorem does not require them.

## Verification and remaining question

Lean checks the all-t integer product-box inequality, including
prime-set product injectivity, same-power closure, order divisibility
the two depth-envelope inequalities, norm order and orbit parity, and exact lift residues. Analytic estimates and the
connection to the particular logarithmic discriminant are written
proofs. The independent Python script enumerates actual box
occupancies, tests exact cyclotomic root orders at zeros using gcd
and finite-field factors, and checks dense source-polynomial
resultants without the harmonic formula for a small panel.

    python3 Yamamura/Research/check_growing_subroot_bands.py
    python3 scripts/verify.py

Neither counting nor nonvanishing gives the negative unit required
at a prescribed degree. See the companion failure note.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.GrowingSubrootBands` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,202 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.GrowingSubrootBands` compiles under Lean 4.36 and is kernel-checked: the all-t product-box injection/packing bound, group order and conductor divisibility, depth envelopes, norm/orbit arithmetic, and the upper-edge anchor residues behind the growing-band torsion exclusion below prime roots. Registered as graph node `growing-subroot-bands-input`. Analytic counts, discriminant linkage, and the exact compound extension remain unformalized.
