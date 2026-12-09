# Exact local squareclasses at two deep harmonic exceptions

Refs #1 (target/exploration), #2, #42, #131, #146, #152. Primary role: mathematical research. No target/graph/active-route edits. Candidate proof, not Lean checked.

## Statement

Let p>=5 be prime, m odd positive and p-free, h=floor(log_p m), b=floor(m/p^h), H_m=sum_(k=1)^m 1/k, and H_b(X)=sum_(j=1)^b X^j/j in F_p[X]. Assume

* v_p(H_m)=2, with c=H_m/p^2 mod p not equal to -1;
* R=Res(G_m,H_b) is nonzero in F_p, where G_m=(X^m-1)/(X-1).

For n=m p^a, a>=1, put D_n=disc(F_n). Then
v_p(D_n) mod 2 is 1 for a=1 and (a+1) mod 2 for a>=2.
The normalized unit mod p is (-1)^((n-1)/2) m R, for every a.
In particular, for n=1 mod4 and odd a>=3, D_n is a square in Q_p iff mR is a quadratic residue. For every positive even a the odd valuation proves global nonsquareness. Unlike an even-order assumption on every divisor of m, the gcd condition checks all nonidentity tame fibers at once.

## Proof

Let A=p^(h+a) F_n. Its reduction is H_b(X)^(p^(h+a)), by selecting exactly the highest p-power layer in the coefficients. Every n-th root uniquely equals eta xi with eta^m=1, xi^(p^a)=1. For eta!=1, reduction is nonzero by the resultant hypothesis, since p does not divide m and reduction preserves the tame roots. Their product is a p-unit and its residue is R^(p^(h+2a))=R, by taking the product over the nonidentity tame roots and the p^a wild roots. No residue-degree assumption is required.

At eta=1, use the exact decomposition of indices by their p-valuation:
    
    A(xi)/p^h = p^a + H_m + sum_(i=1)^a p^i S_i(xi^(p^(a-i))),
    S_i(T) = sum_(1<=r<=m p^i, p does not divide r) T^r/r.

All S_i are p-integral; S_i(1)=0 mod p by complete residue blocks. Also S_1(1)=0 mod p^2: expand 1/(jp+r)=1/r-jp/r^2 mod p^2; the complete sum of inverse squares is 0 mod p for p>=5, and the complete sum of inverse first powers is 0 mod p^2 by pairing r with p-r and using the inverse-square sum. In addition S_1'(1)=m(p-1) mod p is a unit. For a nontrivial primitive p-th root lambda, Taylor expansion at 1 gives v_p(S_1(lambda))=1/(p-1), with normalized leading coefficient S_1'(1) after division by lambda-1.

For a=1, every xi!=1 gives v_p(A(xi))=h+1: the term p dominates H_m and pS_1(xi). The product has valuation (p-1)(h+1), even, and normalized unit 1. For a>=2, split the nonidentity wild roots into two groups:

* exact order p^a: the i=1 term has valuation h+1+1/(p-1), strictly below all other terms, so it dominates. There are e=(p-1)p^(a-1) such roots. Their product has valuation e(h+1)+p^(a-1), odd. Its normalized unit is 1: the shifted p-th roots lambda-1 have product p over primitive lambda, each occurring p^(a-1) times, and S_1'(1)^e=1 mod p.
* order dividing p^(a-1), except 1: the first layer is pS_1(1), of valuation at least 3 before multiplying by p^h. The i=2 term has valuation strictly above 2 (because its argument reduces to 1 and S_2(1)=0 mod p); higher terms are at least 3. Thus A(xi)/p^(h+2) has residue c+[a=2], nonzero by assumption. There are p^(a-1)-1 such roots, even and divisible by p-1. Their product valuation is even and normalized unit 1.

Hence the identity contribution has parity 0 at a=1, 1 for a>=2, and normalized unit 1 in all cases. The discriminant identity
D_n=(-1)^((n-1)/2) n p^(-(h+a)(n-1)) Res(G_n,A)
now gives the claim, since n-1 is even. The square criterion uses the standard odd-p local squareclass characterization by valuation parity and residue of the normalized unit. This elementary depth-two specialization is consistent with #131 and does not require the general staircase.

## Exact exceptions and implications

Define
M=17791676830924374721630771744271352293524027372510757550456420852609526321 (#152)
and Q=45003341974205589504520903594744563757566809845710741787 (#146).
No primality of Q is needed for the calculation.

|p|m|h|b|c|R|mR mod p|Euler character|
|---:|---|---:|---:|---:|---:|---:|---:|
|433|M|27|116|369|310|351|+1|
|83|Q|28|82|3|69|36|+1|

Consequently:
* For n=M*433^a, every even positive a (and a=1) has nonsquare discriminant. This is a new unbounded tower for the residual M itself; the previous #152 only addressed odd a. The 433-local discriminant is genuinely square for every odd a>=3, not just a failed sufficient test. Any resolution of those odd exponents requires a different prime or a global method.
* For n=Q*83^a, a=1 and all even a have odd 83-valuation; for odd a>=3 the 83-local discriminant is square. Even a also has n=3 mod4, so this is not a new degree family in that case. No assertion that Q is prime, and no target counterexample.

## Exact computation

For p-integral H_m compute p^h H_m modulo p^(h+3) by splitting k=p^j r. Each unit sum U(N)=sum_(r<=N,p not dividing r)1/r is evaluated modulo p^K using geometric expansion 1/(pt+s)=sum_(i<K)(-pt)^i/s^(i+1). For N=pB+r the complete-block terms involve power sums T_i(B)=sum_(t<B)t^i. Compute them by exact integer division using (i+1)T_i=B^(i+1)-sum_(j<i) binom(i+1,j)T_j. This is not a truncated harmonic search: the finite precision is exact for these two fixed m.

For R, set f=H_b/X. Compute G_m mod f by binary concatenation of geometric sums. Independently compute X^m mod (X-1)f and divide the difference from 1 by X-1 to recover the same remainder. With w=G_m mod f, gcd(f,w)=1 and resultant symmetry (m-1 even) gives R=lc(f)^(m-1-deg w) Res(f,w), since Res(G_m,X)=1.

Replay: python3 Yamamura/Research/check_depth_two_identity.py
Equivalent local file ran with Python 3.13 / SymPy, 90 direct unit-sum checks, two independent polynomial remainder comparisons and exact resultant/unit certificates; PASS, 24.01s, peak RSS 130584 KiB. A third p=233 case was explored but omitted from the submitted checker because the independent extended-modulus verification exceeded the run budget. It is not claimed as a verified result.

Lean/lake/elan unavailable. Cache, repository tests, Lean and verifier NOT RUN. First formal goal: prove the depth-two identity-fiber layer calculation with v_p(S_1(1))>=2 and unit derivative, then combine finite-field resultant reduction and exact certificates. Next commands:
    
    python3 Yamamura/Research/check_depth_two_identity.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No graph promotion or final theorem. The concrete obstruction left is a different local prime for every odd a>=3 on these two towers, as well as general pointwise discriminant nonsquareness.
