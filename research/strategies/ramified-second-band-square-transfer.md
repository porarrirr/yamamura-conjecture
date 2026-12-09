# Shallow ramified cofactor transfer and exact singular second-band squareclasses

Role: mathematical research, target/exploration, #1. Related #10, #21, #40, #54, #122. The new delta is a full-depth h+1 cofactor transfer by cancellation of the complete nonidentity block, and an exact normalized-unit formula in the singular second band with ramification a>=2. #21's first digit is recovered with the constant term absent; no novelty claimed for that digit calculation alone. No selected route, target, or graph edits.

## General transfer lemma (candidate)

Let p be an odd prime, d>=1 prime to p, a>=2, n=d*p^a, h=floor(log_p d), e=h+a, A=p^e F_n. Work in a finite p-adic field containing the roots of unity of order n, with v(p)=1. Let eta be a nonidentity d-th root of unity, xi a p^a-th root, and put B_d(Y)=p^h sum_{j=1}^d Y^j/j (no constant term). Then

    v(A(eta xi)-B_d(eta^(p^a))) > h+1.

Indeed, the terms with p^a|k agree exactly with B_d(eta^(p^a)). The constant p^e and the terms with v_p(k)<=a-2 have valuation >=h+2. The remaining terms with v_p(k)=a-1 equal

    p^(h+1) sum_{1<=j<=dp, p not dividing j}
       (eta xi)^(p^(a-1)j)/j.

After dividing by p^(h+1), reduce in the residue field. The wild root xi reduces to 1. Write j=bp+r, 0<=b<d, 1<=r<p. The reduction is

    (sum_{b=0}^{d-1} bar(eta)^(p^a*b))
      * (sum_{r=1}^{p-1} bar(eta)^(p^(a-1)*r)/r) = 0,

since bar(eta) still has exact order >1 prime to p. Hence the strict inequality, also when the finite logarithm vanishes. In particular, whenever t_eta=v(B_d(eta^(p^a)))<=h+1, all wild roots in that fiber have the exact same valuation t_eta and identical normalized residues. The comparison holds for arbitrary a>=2, independent of a's size. This is a statement about shallow cofactor depth, not a claim for deeper singularities.

At eta=1 the complete block need not cancel. The weaker bound v(A(xi)-B_d(1))>=h+1 follows directly by coefficient splitting and suffices when v(B_d(1))<=h. We do not assume it holds strictly in general.

## Exact second-band squareclass

Assume additionally p>3, d odd, n=1 mod 4, 2*p^h<=d<3*p^h, and (-2)^d=1 mod p. The odd d implies h>=1. Let z be the Teichmuller lift of -2, so z^p=z, z^d=1. Define B=B_d(z), t=v_p(B) and b=p^(-t)B, and assume t<=h+1 (t is a positive integer). Then

    [disc(F_n)] in Q_p*/Q_p*^2 = [6*p^(a+t)*b].

Proof: A is p-integral and reduces to H2(X)^(p^e) with H2(X)=X+X^2/2. The normalized discriminant satisfies disc(F_n)=n*p^(-e*(n-1))*Res(G_n,A), G_n=(X^n-1)/(X-1), by F_n'=G_n and lc(F_n)=1/n. The sign is positive under n=1 mod 4. Since n-1 is even, only n and the resultant affect the squareclass.

The identity fiber omits xi=1 and its p^a-1 values are units reducing to 3/2, so their product is a square in Q_p. The singular nonidentity fiber is exactly eta=z: H2 vanishes at -2 and at zero, and all roots of unity are nonzero. Frobenius preserves z. The transfer lemma gives A(z xi)/B a unit reducing to 1 for all xi. Their product is in Q_p by Galois invariance and has residue 1, hence is a square by Hensel. The whole singular fiber has squareclass B^(p^a), i.e. B. All remaining tame fibers are units. Their product is rational over Q_p, and its residue has squareclass that of

    T=product_{eta^d=1, eta!=1,-2} H2(eta) = d/(3*2^d) in F_p.

In fact the Frobenius permutation of the nonsingular roots does not change the product, and the p^a repetitions only raise T to an odd power. To compute T, the product of all nonidentity d-th roots is 1 because d is odd; after deleting -2 it is -1/2. The product of (eta+2) after deleting 1 and -2 is -G_d'(-2), since d-2 is odd. Differentiating the geometric quotient gives G_d'(-2)=d*(-2)^(-1)/(-3)=d/6, as (-2)^d=1. Including the factor 2^(-(d-2)) yields T=d/(3*2^d). Its class is d/6 because d is odd. Thus multiplying by n=d*p^a leaves class p^a B/6, equal to 6*p^(a+t)*b as claimed.

Consequently, for even a, t odd suffices; for even t, the Legendre symbol of 6*b being -1 suffices. Both apply at actual odd-square degrees d=s^2. No assumption of nonsingularity at the original leading digit is used.

## Exact digit replay and seven infinite square families

Let Q=p^h. For K>=1, compute B mod p^K using z_K=(-2)^(p^(K-1)) mod p^K and

    B = sum_{j=0}^{min(h,K-1)} p^j
          sum_{1<=u<=floor(d/(Q/p^j)), p not dividing u} z_K^u/u mod p^K.

This follows by partitioning k according to its p-valuation; z_K^p=z_K. Each inner sum has at most 3*p^j terms. Thus fixed precision is independent of d's magnitude. At K=2, r=floor(d/p^(h-1))-2p, the residue B/p is

    3*((3^(p-1)-1)/p) + 4*sum_{u=1}^r (-2)^u/u mod p.

For the derivation, the leading term z+z^2/2 divided by p is 2*Q_p(2); the complete two blocks of the next layer give -sum_{u=1}^{p-1}(-2)^u/u, and the partial block gives 4 times the prefix. The binomial identity for the finite logarithm makes the full sum 2*Q_p(2)-3*Q_p(3) mod p. Unlike the unramified e=1 F_n computation, B has no constant term.

All rows below satisfy the band, the root condition, p-free s, and the shallow bound. Residues are the least nonnegative B mod p^4. u is 6*(B/p^t) mod p.

|p|s|h|B mod p^4|t|u|
|---:|---:|---:|---:|---:|---:|
|11|5|1|9724|1|2|
|11|205|4|4356|2|7|
|11|1975|6|9317|3|9|
|19|27|2|74670|1|1|
|19|2439|5|50901|2|10|
|19|49275|7|61731|3|16|
|43|63|2|70004|1|7|

The two even-depth rows have Euler symbols -1, not just even valuation. Therefore for every row and every k>=1, n=(s*p^k)^2 has a nonsquare discriminant in Q_p, hence in Q. The published irreducibility and alternating containment give the corresponding S_n cases. In particular the depth-three rows survive two vanishing initial digits. The dyadic difficult third quarter is hit infinitely often in each tower: log_2 p is irrational by unique prime factorization, so the fractional parts of log_2(s^2)+2k log_2 p are dense and visit (log_2(3/2),log_2(7/4)) infinitely often. Other witnesses may already certify some or all individual degrees; the mathematical delta is this explicit ramified witness and general transfer.

## Verification and handoff

Local Python standard-library replay passed (4.30 s, peak 230132 KiB). Seven exact seed residues, independent full coefficient evaluations of five seeds with d<=4,000,000, 11 additional small coefficient controls, three complete coefficient expansions modulo X^(p^a)-1 for n=3025,33275,263169, 73 first-digit controls, and 213 synthetic-division nonsingular product checks. The two large seeds not directly summed are evaluated by the exact sparse formula. Full rational discriminants were not computed for these large degrees. The finite controls do not substitute for the p-adic argument.

Replay:
    python3 Yamamura/Research/check_ramified_second_band_transfer.py

Lean/lake/elan not available in this environment. Cache, repository unit tests, and verifier NOT RUN. First unresolved formal goal: normalize coefficients and prove the strict valuation inequality for the complete nonidentity block (the geometric sum cancellation); then prove the rational fiber norm reduction and Hensel squareclass; finally formalize the seven modular certificates. Related #54/#117 for the resultant and Galois reduction.

    lake exe cache get
    python3 Yamamura/Research/check_ramified_second_band_transfer.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining mathematical goals: cofactor depths >h+1, multiple singular tame roots in higher bands (where valuations may cancel), and a pointwise witness for every remaining odd square degree. No complete proof or refutation, no route selection or graph state promotion.
