# Even residue-degree singularities do not obstruct ramified valuation parity

Refs #1 (target/exploration), #15, #42, #109. Primary role: mathematical research. Candidate, Lean not run. This combines the exact norm decomposition of #15 with the pure-wild Taylor calculation of #42, removing the latter's nonsingularity hypothesis on all *even-degree* nonidentity residue factors. No claim of priority for those two ingredients.

## Exact parity theorem

Let p be an odd prime, m a positive odd integer prime to p, a>=1, n=m p^a, h=floor(log_p m), b=floor(m/p^h), e=h+a. Write F_n=1+sum_(k=1)^n X^k/k, G_n=(X^n-1)/(X-1), A=p^e F_n, H_b=sum_(j=1)^b X^j/j in F_p[X], and t=v_p(A(1)). Assume every irreducible factor of gcd(G_m mod p,H_b) has even degree (the gcd may be 1). Then

    v_p(disc F_n) = a + min(a,max(0,floor((t-h)/2))) (mod 2).

In particular, if a is odd and t<=h+1, the discriminant is nonsquare. Arbitrarily deep and simultaneous nonidentity singularities in even residue degree are allowed.

Proof. All A evaluations at nth roots of unity are nonzero. Indeed over C, multiplying F_n(z)=0 by 1-z at |z|=1 would give 1 as a positive convex combination of z^k for k=2,...,n and z^(n+1), with the last two consecutive powers present; equality forces z=1, impossible. Here n>=3. This algebraic nonvanishing transfers to the p-adic splitting field.

The normalization A is p-integral and its residue polynomial is H_b^(p^e). Each nth root is uniquely omega xi, with omega^m=1 and xi of order p^j (0<=j<=a). For a nonidentity omega, the Frobenius orbit of its residue has degree f, and the corresponding unramified field K/Q_p has degree f. For j>=1 adjoining a primitive p^j root is totally ramified of degree E_j=(p-1)p^(j-1), by Eisenstein for Phi_(p^j)(1+T); for j=0 use E_0=1. These are independent extensions, and their embeddings enumerate the full orbit of pairs. The norm valuation from this compositum to Q_p is f times the integer-valued valuation in the compositum. Therefore when f is even its contribution to v_p(Res(G_n,A)) is even, without any assumption about the depth of the root evaluation. If f is odd, the hypothesis implies H_b does not vanish at the residue of omega (reduction of the prime-to-p roots is injective); since xi reduces to 1, A(omega xi) is a unit. Thus *all* nonidentity tame orbits contribute even valuation. This is the key relaxation of #42.

It remains to account for omega=1, j=1,...,a. Write z=xi and pi=z-1, v_p(pi)=1/E_j. Since F_n'=G_n, Taylor expansion at 1 gives the exact identity

    A(z)-A(1)=p^e sum_(l=1)^n binom(n,l) pi^l/l.

For c=v_p(l), each summand has valuation at least e+a-2c+p^c/E_j, using binom(n,l)=(n/l)binom(n-1,l-1). This lower bound strictly decreases until c=j and strictly increases thereafter: the successive difference is -2+p^(c-j+1). At c=j equality at l=p^j follows because binom(n-1,p^j-1) is a p-unit by Lucas (the lower a base-p digits of n-1 are all p-1). All other l in that class have strictly larger valuation. Therefore v_p(A(z)-A(1))=h+2a-2j+p/(p-1), nonintegral. Since t is an integer, no cancellation with A(1) is possible. The norm of A(z) over this purely ramified layer contributes valuation

    E_j * min(t, h+2a-2j+p/(p-1)).

It is odd exactly when t>=h+2a-2j+2. Counting j gives min(a,max(0,floor((t-h)/2))). Finally disc(F_n)=(-1)^(n(n-1)/2) n p^(-e(n-1)) Res(G_n,A); n-1 is even, so the remaining contribution is a mod 2. This proves the stated candidate.

A sufficient check valid for all odd a is finite: put S=p^h sum_(k=1)^m 1/k. If both S and S+p^(h+1) are nonzero mod p^(h+2), then t<=h+1 for every a>=1. Indeed from the harmonic recurrence p^a sum_(k<=mp^a)1/k = sum_(k<=m)1/k + sum_(r=1)^a p^r U(mp^r), with U(N)=sum_(1<=k<=N,p not dividing k)1/k, every U(mp^r) is zero mod p by complete blocks. Thus A(1)=S+p^(h+a) mod p^(h+2). For a>=2 the constant is zero mod that precision; for a=1 it must be retained.

## Fixed multipliers 17 and 19: smaller residual prime classes

For prime m, every nonidentity mth root over F_p has degree ord_m(p). In particular for m=17, any p not 1 mod 17 has even degree; for m=19, every p with p^9 != 1 mod 19 has even degree. The theorem applies regardless of whether the harmonic norm is singular. For p>m, h=0, the finite check is automatic if p does not divide the numerator of the harmonic sum. For the hard congruence n=mp^a=1 mod4 with a odd, the harmonic-identity exceptions in #109 are exactly (m,p)=(17,37),(19,7440427): independently compute H_m(1) and H_m(1)+p mod p^2 as respectively (370,407) and (14594241311533,14594248751960); these are nonzero and both p have even order modulo m. Other harmonic numerator factors for p>m give n=3 mod4 (negative discriminant), already known.

Consequently:
* For m=17 and every odd a>=1, p>17, the only possible exceptions to nonsquareness remaining under the combined #109 reduction and this theorem satisfy p|C17, p=1 mod17 and p=1 mod4. The explicit factors 647 and 17443 of the harmonic norm are both 3 mod4.
* For m=19 and every odd a>=1, p>19, the possible exceptions satisfy p|C19 or p=93788553883, with p=3 mod4 and p^9=1 mod19. For a=1, #109 already supplies a separate local witness for the explicit prime 93788553883. Its odd powers a>=3 are not discharged here. Even a for m=19 give n=3 mod4.

C17 and C19 are the exact composite cofactors of #109, reproduced in the checker. If p>10^8 divides C19 and f=ord_19(p) is 3 or 9, then p^f divides C19 (the prime-to-p resultant is a product of unramified orbit norms, each of degree f). In particular p<=C19^(1/f); no factorization of C19 is asserted. The reductions do not solve the remaining split-prime exceptions. The previously established #109 bounded sieve is external to this replay; not claiming a new bound of that type.

## Five explicit singular tower certificates

Rows (p,m,h,b,gcd, S mod p^(h+2), (S+p^(h+1)) mod p^(h+2)):

    11 63  1 5  X^2+X+1       771 892
    11 111 1 10 X^2+X+1       858 979
    13 105 1 8  X^2-4X-4      131 300
    19 115 1 6  X^2-4X+1      942 1303
    89 45  0 45 X^2+24X+1     3817 3906

Each displayed quadratic is irreducible over its respective residue field. Thus each of these five families n=m p^(2k+1), k>=0, has odd discriminant valuation at p. None passes the nonsingular normalized-resultant criterion at p. In particular (89,45) illustrates p>m with genuine singularity but even residue degree. These are explicit applications of the new sufficient condition, not claims that no other local witness exists.

Independent full multiplication determinants at n=693,1221,1365 yield v_p(Res(G_n,A))=22,32,26 respectively, hence discriminant valuations -1361,-2407,-2701 (all odd). Modular elimination uses a unit pivot when available, else factors p from the entire remaining matrix, records its dimension as valuation increment, and decreases precision by one digit. It never equates a zero residue with an exact zero. K=5 digits suffice in all four direct runs, and int64 bounds are checked. Negative control n=21,p=3 gives t=3,h=1,a=1 and full V=5; discriminant valuation parity is even. This verifies why the pure-wild correction cannot be omitted (also known in #15).

Replay: python3 Yamamura/Research/check_even_residue_ramified_parity.py. Python 3.13, SymPy 1.14.0, NumPy 2.3.5. Five gcd/factor and harmonic checks, four full multiplication determinant checks, two exact harmonic norm factorizations into stated factors and residuals, primality of explicit small factors by trial division, two identity exceptions, all passed in 10.37 s, peak RSS 174564 KB. No floating point approximation; no unbounded computational coverage.

## Handoff

Lean, cache, project tests, verify.py NOT RUN: lean/lake/elan unavailable locally. First unresolved formal obligation: formalize the norm valuation as residue degree times the normalized integral extension valuation (building on #15), then combine its parity with the unique Taylor minimum from #42; the finite-field gcd condition ensures odd-degree tame factors are units. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Keep candidate status. The known A_n containment remains the external literature bridge, not a checked declaration here. The global conjecture, notably arbitrary odd square degrees, is still open; this removes a depth obstruction in the odd-exponent ramified route but does not give a varying auxiliary prime for prime squares. Next mathematical step: target odd-degree singular norms, particularly split residual prime factors of C17/C19, and study normalized unit character when valuation parity is even. No changes to Target, Result, graph or active route.
