# Quantitative independent-character sieve for rational-slope square towers

Scope: target, exploration, root #1; complements #2 and #27/#29.
The concurrent second-band-rational-slope-independent-shifts scope overlaps the qualitative argument below. The distinct delta is an unconditional growing-character quantitative bound (not merely fixed-K density) and independently replayable full polynomial resultant tests. No route selection or target changes.

## Exact claim (mathematical proof candidate, not Lean-checked)

For odd p>3 prime, odd integer c>=3, and positive even e, put
  t=p^e, s=3(t-1)/2+c, n=s^2, q=t^2=p^(2e).
If t>=5c, then 2q<=n<3q, n=1 mod 4. Put A_c=(2^(c²)+1)/3.
If (A_c/p)=-1, disc(F_n) is nonsquare in Q_p. The same p certifies every even exponent e with p^e>=5c, including all positive even e when p²>=5c.

Proof: s is odd because t=1 mod 8. Also 3t/2<=s<17t/10 when t>=5c and c>=3, so 2t²<=s²<3t². Since p^e-1=(p-1)(1+p+...+p^(e-1)), and the sum has even parity, s=c mod (p-1). Hence n=c² mod (p-1).

Write G_n=1+X+...+X^(n-1), F'_n=G_n. The discriminant is n Res(G_n,F_n) for n=1 mod 4. In Q_p, multiplying F_n by q multiplies the resultant by q^(n-1), a square. As n=s², its square class is that of R=Res(G_n,q F_n).

In Z_(p)[X], q F_n reduces to H_2(X^q), where H_2(Y)=Y+Y²/2. Indeed the only denominators with p-valuation 2e are q and 2q; every other coefficient vanishes. Frobenius^2e permutes the multiset of roots of G_n over an algebraic closure of F_p (including multiplicities if p divides n). The monic resultant thus reduces to
  Res(G_n,H_2) = 2^(-(n-1)) G_n(-2),
because the product of all roots of G_n is 1 and n-1 is even. Since p>3, G_n(-2)=(2^n+1)/3 for odd n and equals A_c modulo p by Fermat's theorem. The power of 2 prefactor is a square, not necessarily 1. If A_c is a nonresidue, R is a unit with nonsquare residue, proving the claim. No assumption p∤n is needed.

For each such fixed p and c, these certified degrees also meet the unresolved dyadic quarter [3Q/2,7Q/4) infinitely often, where Q=2^floor(log2 n). For e=2k, log2(n)=4k log2(p)+log2(9/4)+o(1); log2(p) is irrational by unique factorization. Weyl's elementary irrational rotation theorem gives limiting proportion log2(7/6)>0 of these exponents in that quarter (boundary perturbation does not affect the limit).

## Independent characters and growing-K bound

Choose the first K distinct odd primes c_1,...,c_K. Every A_c is a positive odd integer with A_c=3 mod 8 (since c²>=9), hence nonsquare. For distinct c,d,
  gcd(2^(c²)+1,2^(d²)+1)=2^gcd(c²,d²)+1=3.
The identity follows by Euclidean reduction on odd exponents, or the usual gcd identity for a^u+1 and a^v+1 with both quotients by gcd odd. Dividing by 3 yields gcd(A_c,A_d)=1. Thus the positive squarefree kernels d_i>1 are pairwise coprime and odd, and d_i=3 mod 8. In particular their square classes are independent.

For fixed K, quadratic reciprocity and CRT give exactly phi(M)/2^K reduced residue classes modulo M=4 product_i d_i on which every (d_i/p)=+1. To see this without invoking Chebotarev: fix the odd residue modulo 4; for each i, the condition prescribes one sign of the Jacobi character (p/d_i), which is nontrivial on the units modulo d_i since d_i>1 squarefree. Exactly half of those units qualify. Independence follows from pairwise coprimality and CRT. Dirichlet's theorem in its prime-number-theorem-in-progressions form therefore gives a fixed-K limiting relative density 1-2^-K of primes certifying at least one tower. The finite excluded primes dividing M or with p²<5c_K do not affect that conclusion.

**Growing K (new quantitative step).** For real X sufficiently large, choose
  K=floor(a (log X)^(1/3)/(log log X)^(2/3))
with a sufficiently small absolute positive constant. The standard prime bound c_i=O(i log(2i)) gives
  log M <= log 4 + sum_i log A_(c_i)
        <= log 4 + (log 2) sum_i c_i²
        = O(K³ log²(2K)).
Consequently M<=X^(1/2) for a small enough a. Also c_K=O((log X log log X)^(1/3)).
Count all integers in the exceptional reduced residue classes (not only primes):
  # <= (X/M+1) phi(M)/2^K <= (X+M)2^-K.
The primes dividing M number at most log_2 M, and those with p²<5c_K number at most sqrt(5c_K). Include p=2,3 as well. For every remaining prime p<=X outside the exceptional residue classes there exists an odd prime c<=c_K with (A_c/p)=-1 and p²>=5c, so p certifies the entire even-exponent tower. Dividing by pi(X) (Chebyshev's lower bound suffices) yields
  exceptional proportion <= O(log X * 2^-K + log² X/X)
                         = exp(-Omega((log X)^(1/3)/(log log X)^(2/3))).
Here “exceptional” means no qualifying c among the stated first K shifts, not no local witness at any prime. No uniform PNT in arithmetic progressions, GRH, or growing-field Chebotarev is needed. Constants are absolute but not optimized. This is a bound on primes p furnishing a tower, not on individual square degrees s².

## Reproducible tests and limitations

Run python3 Yamamura/Research/rational_slope_squareclasses.py (Python 3, SymPy 1.14.0 in the test environment). Tests: 9 constants, 36 pairwise gcds, 8116 exact band/congruence cases over primes p<2000 and e in {2,4,6}, 3810 nonsquare residues, 8 independent full polynomial modular resultants over p=5,7. The latter construct every rational coefficient modulo p after normalizing and run a Euclidean resultant recurrence, retaining the exact square prefactor. Example hard-quarter n=12981609, p=7, c=3, e=4; n=6365529, p=41, c=3, e=2.

Lean and standard repository harness not run: lean/lake unavailable in the execution environment and no full checkout. First formal obligation: the monic resultant under Frobenius substitution, including multiplicities, then the second-band polynomial reduction. The square-shift congruence and mod-8 obstruction are kernel-compiled in `Yamamura.Research.RationalSlopeSquareclasses`. Next commands: lake exe cache get; lake env lean Yamamura/Research/RationalSlopeSquareclasses.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.

The main pointwise obstruction remains: for an arbitrary odd s there is no proof it is of the constructed form with a qualifying p, nor that an unrelated degree-dependent prime exists. These towers are thin; a density-one statement about primes does not imply density-one among square degrees, let alone a complete proof. In particular the argument cannot be substituted for the final theorem. A next distinct task is to convert the explicit small-shift character test to a covering criterion for a prescribed s or prove a precise obstruction to that step.
