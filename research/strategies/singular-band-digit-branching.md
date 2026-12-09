# All-depth singular second-band digit branching

Refs #1 (target/exploration), #21, #56, #151. Primary role: mathematical research. Proof candidate, not Lean-checked. No graph/route/Target change.

## Exact claims

Let p>=5 be prime, n=1 mod 4, p not dividing n, 2p^e<=n<3p^e, and (-2)^n=1 mod p. Write D_n=disc(F_n), A=p^e F_n. Let z be the Teichmuller lift of -2 in Z_p, so z^p=z and z^n=1. Then:

1. The full local squareclass is [D_n]=[6 A(z)] in Q_p^*/Q_p^{*2}. In particular v_p(D_n)≡v_p(A(z)) mod 2.
2. For 1<=k<=e, put D=floor(n/p^(e-k+1)), T_k(D)=p^(k-1) sum_{1<=j<=D} z^j/j. Then A(z)≡T_k(D) mod p^k.
3. Set B(p)=min(ceil(p/2), min_{1<=H<p}(1+H(H-1)/2+floor((p-1)/(H+1)))). There are at most B(p)^(k-1) leading k-digit prefixes D with T_k(D)=0 mod p^k. B(p)<p and B(p)=O(p^(2/3)).
4. Among odd square roots s with 2p^e<=s²<3p^e, p not dividing s and (-2)^(s²)=1 mod p, the number with v_p(A(z))>=k (2<=k<=e) is at most B(p)^(k-1) (1+p^(e/2-k+1)/(2 sqrt(2))). In particular choosing k=floor(e/2)+1 gives an exponentially small relative exceptional fraction O_p((B(p)/p)^floor(e/2)). This is a bound on deep singularity, not on all local squares.
5. Complete 19-adic singular second-band classification for e>=4: assume 9|n (equivalent to (-2)^n=1 mod 19), 19∤n, n=1 mod 4. Let r,b be the second and third most significant base-19 digits, respectively (leading digit 2). D_n is a square in Q_19 exactly in the following cells:
   - r=7, b in {1,4,6,10,15};
   - r=13, b in {0,1,2,3,5,6,8,14,15,17,18}.
   In all other cells D_n is nonsquare. This gives infinite new explicitly certified singular families, conditional only on the arithmetic hypotheses, without a depth or size restriction on n besides e>=4.

## Proof of the local unit factor

By #21/#151, D_n=n p^(-e(n-1)) Res(G_n,A) with G_n=(X^n-1)/(X-1), and A mod p = (X+X²/2)^(p^e). G_n is separable mod p, and the unique common root is a=-2 (not 1 since p>=5). The exact lift is z, since its order divides n and p-1. Factor G_n=(X-z)J. Res(G_n,A)=A(z)Res(J,A), the second factor a unit. Over a splitting field of the residue field,
product of roots of J = a^(-1), and product over those roots x of (x-a) equals -G_n'(a) because deg J=n-2 is odd. Differentiating gives G_n'(a)=n a^(-1)/(a-1). Thus
Res(J,X+X²/2)= -n a^(-2)/(2^(n-2)(a-1)) = n a^(-2)/(3*2^(n-2)).
Raising to p^e preserves its unit squareclass. The discriminant prefactor p^(-e(n-1)) is square, and multiplication by n makes the complementary unit class [6]. Hensel's criterion for odd-p units completes claim 1. A(z) is nonzero by separability (see #151); hence its valuation and squareclass are defined.

## Prefix recursion

In A(z)=p^e + sum_{j<=n} p^e z^j/j, terms not divisible by p^(e-k+1) in the denominator index have coefficient valuation >=k. The constant vanishes mod p^k since e>=k. Substitute j=p^(e-k+1)i in the remaining terms, using z^p=z. This gives T_k(D). All summands of T_k are integral since D<3p^(k-1)<p^k.

For 0<=b<p, separating multiples of p in the child sum gives the exact identity
T_(k+1)(pD+b)=T_k(D)+p^k sum_{j<=pD+b,p∤j} z^j/j.
In particular child zero mod p^(k+1) requires parent zero mod p^k. For such a parent, the child quotient mod p is C_D+ a^D H_b(a) for some C_D in F_p, where H_b(a)=sum_{1<=i<=b} a^i/i. Thus all children that stay zero form one fiber of the weighted partial sums. The root prefix 2 is zero mod p.

## Uniform fiber bound (also valid for a nonzero in any extension of F_p)

Fix c and list the b in [0,p-1] with H_b(a)=c in increasing order. Consecutive such b cannot be adjacent. For any 1<=d<p, H_(b+d)-H_b=a^b sum_{i=1}^d a^i/(b+i). Multiply by the product of denominators. The resulting polynomial in b has degree at most d-1 and is nonzero: evaluation at b=-j for 1<=j<=d leaves precisely a^j times a product of nonzero distinct differences. Hence there are at most d-1 pairs (b,b+d) in the domain with equal values. Among consecutive gaps of the chosen fiber, at most sum_{d<=H}(d-1)=H(H-1)/2 are short; at most floor((p-1)/(H+1)) are long, since their sum is <=p-1. Adding one proves B(p), and taking H=floor(p^(1/3)) gives the stated asymptotic. The adjacent-gap bound gives ceil(p/2). Inductively the tree has at most B(p)^(k-1) zero prefixes.

## Count and exact limiting distribution on square degrees

For a prefix D, roots s lie in [sqrt(D p^(e-k+1)), sqrt((D+1)p^(e-k+1))). Its length is at most p^(e-k+1)/(2 sqrt(2p^e)), so it contains at most one plus that many integers. Sum over the zero prefixes to get claim 4. If h=ord_p(-2) is even there are no odd singular degrees. Otherwise h|s² iff r0|s for r0=product over primes l|h of l^ceil(v_l(h)/2). Since p∤h, odd s with r0|s and p∤s have positive fixed density among integers. The singular square band therefore has asymptotic size c_p p^(e/2), c_p>0, by elementary progression counting. Dividing yields the stated exponentially small bound.

More generally the limiting fraction of square/nonsquare Q_p classes among these singular square degrees as e→infinity exists and is effectively computable: fix k, enumerate the prefixes that have T_k nonzero mod p^k, and classify their valuation v<k and residue of 6 T_k/p^v. A prefix interval contributes limiting conditional weight
(sqrt((D+1)/p^(k-1))-sqrt(D/p^(k-1)))/(sqrt(3)-sqrt(2)).
The omitted total weight is at most (B(p)/p)^(k-1)/(2 sqrt(2)(sqrt(3)-sqrt(2))). The progression-counting error for each fixed k tends to zero. The certified proportions at increasing depths are nested and the gap tends to zero. This avoids an independence assumption on digits or on s² residues.

## Exact p=19 finite certificate

Use z mod p^k = (-2)^(p^(k-1)) mod p^k (successive Frobenius powers lift by one p-adic digit). Direct modular summation of T_k for every D in [2p^(k-1),3p^(k-1)) gives zero lists:
k=1: {2}; k=2: {45,51}=(2,7),(2,13) in base 19; k=3: {980}=(2,13,11); k=4: empty.
For the 38 third-digit children of 45 and 51, compute 6 T_3/19² modulo 19 whenever T_3 has valuation 2. The nonzero quadratic-residue children are exactly the two lists in claim 5. All other nonzero valuation-two children have negative unit character; the unique zero third prefix has valuation 3 for every fourth digit by the empty fourth list. All remaining second digits have valuation 1. This proves the classification assuming the finite certificate and the local-unit identity. The replay checks all 6859 fourth-prefix values; it is not a sample.

## Verification and handoff

Local Python 3.13.5/SymPy 1.14.0, exact integer modular arithmetic. Command:
    python3 Yamamura/Research/check_singular_band_digit_branching.py

Observed PASS: 277045 partial entries for primes 5..2000, 63696 difference-bound checks for every nonzero a at primes <100, 34329 prefix entries at p=11,19,31,43,59,67 (depths 5,4,3,3,3,3), 8 direct square-degree evaluations, 3 independent full integer resultant calculations reduced mod p^3, and exact p=19 classification. Runtime 1.54s / peak 132584 KiB. The finite tests corroborate but do not replace the general proof. Lean/lake/elan absent, git ls-remote failed DNS; standard cache/tests/verifier and Lean NOT RUN. First unresolved formal goal: for distinct nonzero a and 1<=d<p, the numerator polynomial of the weighted harmonic difference has degree <=d-1 and is nonzero (evaluation at -j); then finite gap counting, Teichmuller prefix recursion and resultant squareclass. Next: python3 Yamamura/Research/check_singular_band_digit_branching.py; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py.

Remaining mathematical obstacle: even valuation and positive unit character may occur, and the singular second band may not occur at any chosen prime for a given n. The new tree controls singular branches only, not pointwise negative quadratic character selection across variable primes. No claim of a complete conjecture proof or promotion to formal/linked state.
