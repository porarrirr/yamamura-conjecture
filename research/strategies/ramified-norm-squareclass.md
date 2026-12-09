# Ramified cyclotomic norm square classes and a harmonic-cluster family

Refs #1, target (exploration); extends the scope of #2 and #10, complementary to #11 (unramified primes). Primary role: mathematical research. Candidate; small finite endpoint certificates are Lean verified, while the valuation theory is not.

## Exact local decomposition

Let p be an odd prime, n=m p^b odd, b>=1, p∤m. Let A∈Z[X], G_n=(X^n−1)/(X−1), R=Res(G_n,A), and assume R≠0. All statements concern Q_p. For application take A=L_n F_n. Then for n≡1 mod 4, disc(F_n)=n R/L_n^(n−1), so nR represents its square class.

Factor X^m−1 mod p into distinct monic irreducibles g. For each g of degree d, let K_g/Q_p be the unramified extension of degree d, and ω_g the lift of a root satisfying ω_g^m=1 (unique by Hensel since p∤m). All roots of G_n consist of ω ξ with ω^m=1, ξ of exact order p^j, 0<=j<=b, excluding (1,1). Multiplication is a bijection because gcd(m,p^b)=1.

For j=0 omit g=X−1. Put a_g=A(ω_g), v_g=v_p(a_g), u_g=Norm_{F_(p^d)/F_p}(overline(a_g/p^v_g)). The contribution to v_p(R) is d v_g and its normalized unit is congruent to u_g mod p.

For j>=1 include every g. Put e_j=(p−1)p^(j−1), π=ζ_(p^j)−1. The polynomial h_j(T)=Φ_(p^j)(1+T) is Eisenstein over K_g: monic of degree e_j, constant p, and mod p equals T^e_j by Frobenius. Thus K_g(π)/K_g is totally ramified of degree e_j with residue field F_(p^d), uniformizer π, and valuation w normalized by w(π)=1, w(p)=e_j. Reduce A(ω_g(1+T)) modulo h_j to obtain coefficients c_i∈O_(K_g), 0<=i<e_j. Then
    w_gj = min_i(e_j v_p(c_i)+i).
Indeed finite terms have distinct valuations modulo e_j, hence the unique smallest term cannot cancel. Equivalently let s=min_i v_p(c_i), i0=smallest index attaining s; w_gj=e_j s+i0.

Norm to K_g of π is p, since h_j has constant p and even degree. Writing A(ω_g ζ)=π^w u with u a unit, its norm is p^w Norm(u); the residue of Norm(u) is overline(u)^e_j, a nonzero square. Hensel gives an actual square unit in K_g because p is odd. Norm onward to Q_p preserves squares, and sends p to p^d. Consequently the exact valuation contribution is d w_gj and the normalized unit is a square.

To justify the factorization of the resultant into these norms: in the j-th block the embeddings of K_g(ζ)/Q_p enumerate all conjugate ω of g and all primitive p^j-th roots ζ independently, because the unramified and totally ramified extensions have trivial intersection and their compositum has degree d e_j (also immediate from Eisenstein over K_g). Thus every root of G_n is counted once.

Combining,
    V=v_p(R)=sum_(g != X−1) d v_g + sum_(j=1..b,g) d(e_j s_gj+i_gj),
    Legendre(R/p^V mod p,p)= product_(g != X−1) Legendre(u_g,p).
In particular the ramified contribution to V modulo 2 is sum d i_gj modulo 2. Even-degree residue factors do not contribute to this parity. No restriction p>m, no simple-root/low-valuation hypothesis on A, no approximation of ramified roots is used.

For n≡1 mod4, a nonsquare witness is (b+V) odd or Legendre(m,p) times the above unit character equals −1. If neither holds, this specific local place cannot witness nonsquareness. Finite precision implementation: Hensel-lift the factors of X^m−1 modulo p^K; reduce the coefficient polynomials modulo each lifted monic factor. If all coefficients of a block vanish mod p^K, increase K; never infer a valuation from zero residue. R≠0 guarantees eventual termination. Norm of the unramified normalized unit is the finite-field resultant of g and the corresponding remainder divided by p^v_g.

## Infinite family via harmonic clusters (independent simplification)

Let p odd, m odd coprime to p, c=floor(log_p m), t=floor(m/p^c), b>=2, n=m p^b. Set H_m=sum_(k=1..m) 1/k and s=v_p(p^c H_m). Assume 0<=s<=c+1 and
    sum_(k=1..t) Z^k/k ≠ 0
for every nontrivial m-th root Z in an algebraic closure of F_p. Then
    v_p(Res(G_n,p^(b+c)F_n)) = s(p^b−1),
and the same valuation holds for R (L_n/p^(b+c) is a p-adic unit).

Proof: put B=p^(b+c)F_n, and take a root x=ω ξ where ω^m=1, ξ^(p^b)=1. Reduction of B at x equals sum_(k=1..t) (overline(ω)^(p^(b+c)))^k/k. When ω≠1 this is nonzero, since raising to p^(b+c) permutes the m-th roots. Hence those factors are units.

When ω=1, x=ξ. The terms with p^b|k have sum p^c H_m exactly. Terms with v_p(k)=b−1 have form p^(c+1) sum_(1<=h<=mp,p∤h) ξ^(p^(b−1)h)/h. The sum has zero residue, because ξ reduces to 1 and each of the m complete blocks of p consecutive integers contributes sum_(r=1..p−1) r^(-1)=0 in F_p (p odd). Thus these terms have valuation strictly greater than c+1 (possibly fractional). All lower layers have valuation >=c+2 and the constant p^(b+c) has valuation >=c+2. By s<=c+1, the total valuation is exactly s. There are p^b−1 such nontrivial roots. This proves the claim. In particular, for b odd and n≡1 mod4 the valuation of disc(F_n) at p is odd, since n−1 is even.

Concrete family: p=3, m=7. Here c=1,t=2, H_7=363/140, s=2. The residue polynomial Z+Z²/2=Z(1−Z) is nonzero on all nontrivial 7th roots. For every odd b>=3, n=7·3^b≡1 mod4, so
    v_3(disc(F_n))=b−(n−1)(b+1)+2(3^b−1)
is odd. This proves nonsquareness, and using the published A_n containment, Yamamura for this infinite family. The b>=2 condition cannot simply be dropped: n=21 has v_3(R)=5, not 4, as both the paper and our exact checks show. Other examples p=3,m=19 or 23 (c=2, t=2, s=1 or 2 respectively) give analogous families for odd b>=3. More generally for p=3, t=2, m≡3 mod4 and v_3(H_m)<=1 suffice (with gcd(m,3)=1 and b>=3 odd).

This does not settle odd square n: b even makes the displayed valuation even, and the unit character must be studied separately. No uniform finite-prime coverage claim, no proof of the target. Main graph and fixed target unchanged.

## Independent computation and handoff

Python 3.13.5, SymPy 1.14.0. Run:
    python3 Yamamura/Research/ramified_norm_check.py --max-n 101
34 comparisons (all p|n, n=5,9,...,101) against exact integer resultants, both valuation and normalized unit Legendre character. Observed 4.05s, peak 138964 KB for this scope. Additional exact comparison n=189,p=3: V=52, unit character +1 (odd discriminant valuation); n=21,p=3: V=5, unit character +1. Direct modular quotient determinant comparisons n,p=(21,3),(69,3),(225,3),(225,5),(441,3),(441,7) all matched. Higher full exact sweep through 225 exceeded execution timeout; no coverage claimed for that sweep. See script for replay. No random or floating arithmetic in certificates.

The published reference is Cullinan–Gajek-Leonard, INTEGERS 25 (2025) A39, https://math.colgate.edu/~integers/z39/z39.pdf, especially sections 4–5 for limitations of the large-prime approach. Not claiming novelty relative to unpublished external work.

Small finite endpoint certificates now have Lean declarations. First remaining formal obligation: prove the Eisenstein-basis valuation equality for the unique minimum, then norm of uniformizer and residue norm of units. For the infinite family, first formalize the sum of inverses of all nonzero residues as zero and split the rational polynomial evaluation by p-divisibility; this is a smaller independent formalization task. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Remaining mathematical obstruction: a degree-dependent local witness or global norm nonsquareness for odd square n, in particular prime-power squares.

## A singular-prime witness for infinitely many square degrees

The preceding harmonic-cluster theorem and norm squareclass identity also give a square-degree family, not just odd exponents. Take p=11, m=67^2=4489, c=3, t=3, b=2k with k>=1. Then 11^3<=m<11^4 and floor(m/11^3)=3. Also gcd(m,11)=1, m≡4 mod5, and m≡1 mod11.

In F_11[X], H_3(X)=X+X^2/2+X^3/3=4X(X−1)(X−3). The element 3 has order 5 in F_11^*, and 5∤m, so H_3 has no nontrivial m-th root. The rational harmonic sum satisfies 11^3 H_4489 ≡55 mod121, hence s=1. Exact computation, with no large rationals: for each j=1,...,4489 write j=11^a u, 11∤u, and sum 11^(3−a) * inverse(u,121) modulo 121; the result is 55. See the added certificate script.

Thus for n=4489·11^(2k), V=v_11(R_n)=11^(2k)−1, even but positive. The normalized unit squareclass of R_n equals that of the unramified block by the norm theorem; there every factor is a unit. Writing G_m=(X^m−1)/(X−1), its reduction is, up to the square scalar (L_n/11^(b+c))^(m−1),
    product_(ω^m=1,ω≠1) H_3(ω)
    =4^(m−1) · 1 · m · G_m(3).
Indeed raising ω to 11^(b+c) permutes the roots, their product is 1, and m−1 is even. Since 3^m≡3^4≡4 mod11,
    G_m(3)=(3^m−1)/2 ≡7 mod11,
a quadratic nonresidue (7^5≡−1 mod11). The nonresidue of 7 modulo 11, the evenness of 11^(2k)-1, and the base identity 67^2=4489 are kernel-checked in `Yamamura.Research.RamifiedSquareFamily`; the harmonic certificate modulo 121 and the norm theorem are not yet formalized. The factor m is a square. Hence the normalized unit of R_n is a nonsquare. The factor n/L_n^(n−1) is itself a rational square, so disc(F_n) is not a square in Q_11, and therefore not in Q.

Conclusion: Yamamura's conjecture holds (conditional only on the published alternating-group containment) for every degree n=(67·11^k)^2, k>=1. The smallest degree is 543169. This lies in the singular resultant case (V>0), where the unit-reduction test of #2 cannot directly apply, and the hypothesis p>m of #10 fails. This is an infinite family of odd square degrees. No claim that it is disjoint from all other local witnesses or that it covers all odd squares. First formal obligation for this family: the harmonic sum certificate modulo 121, followed by the norm squareclass theorem.
