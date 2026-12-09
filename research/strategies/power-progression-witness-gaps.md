# Syndetic second-band witnesses on every power-exponent progression

Refs #1 (target, exploration), #2, #36, #43. Primary role: mathematical research. This is a candidate proof, not Lean-verified. Unlike #36/#43 (varying integer roots with logarithmic weights), fix the base and use ordinary exponent density. No graph or route change.

## Claim

For every odd integer b>1, M>=1, 0<=a<M, and finite set S of primes, there exists an odd prime p outside S such that the set of j>=0 with k=a+Mj>=1, n=b^(2k), and disc(F_n) a nonsquare in Q_p contains a set of positive natural density in j and bounded gaps. The prime p may depend on b,M,S but not on j. In particular no entire sufficiently long block in any prescribed exponent progression can consist of exceptions. Infinitely many distinct p separately have this property. This does not assert that every exponent, or even density one of exponents, has a witness.

## Exact second-band identity, including ramification

Write G_n=1+X+...+X^(n-1), q=p^e with e>=1 and 2q<=n<3q, p>=5. The normalized polynomial A=q F_n is p-integral. Its reduction is H_2(X)^q with H_2=X+X^2/2. Indeed only coefficient indices q,2q have p-adic valuation e. For any odd n, regardless of whether p divides n, the monic resultant commutes with reduction and is multiplicative, so
```
Res(G_n,A) = Res(G_n,H_2)^q = Res(G_n,H_2) mod p
           = 2^(-(n-1)) (1+2^n)/3 mod p.
```
Here Res(G_n,X)=1, and Res(G_n,X+2)=G_n(-2)=(1+2^n)/3. This argument does not require distinct roots or an unramified extension. For odd square n, the resultant formula disc(F_n)=n Res(G_n,F_n) holds because n=1 mod4 and F_n'=G_n. The ratio n/q^(n-1) between disc(F_n) and Res(G_n,A) is a nonzero rational square, even if p divides n. Thus a nonzero nonsquare residue above certifies the desired nonsquareness. The factor 2^(-(n-1)) is itself a square.

## Construct infinitely many witness primes

For i>=0 put L_i=M*2^i, B_i=b^(2L_i)+1. Since b is odd, B_i=2 mod8, so each has an odd prime divisor r_i. If i<j then B_j=2 mod r_i. Hence their odd parts are pairwise coprime and the chosen r_i are distinct and unbounded. Since b^(2L_i)=-1 mod r_i and b^(L_i) squares to -1, r_i=1 mod4, r_i>=5.

For such an r, C=(2^r+1)/3 is a positive odd integer congruent to 3 mod4. Some prime p=3 mod4 divides C to odd exponent. Moreover 3 does not divide C: LTE or the expansion of (-1+3)^r gives v_3(2^r+1)=1 for prime r>=5. The order of alpha=-2 mod p is r: alpha^r=1, alpha!=1 as p!=3, and r is prime. Consequently r divides p-1, p>=2r+1, and alpha is a square (its order is odd). Different r give different p. Choose i so r>b and p outside S; then p>b and log b/log p is irrational, by unique factorization.

Fix L=L_i and consider k=a+Lt (these are among the original progression). Let c=b^(2a) mod r, nonzero. Then n mod r = (-1)^t c. Put x=alpha^c in F_p, which is nonzero and !=1. The identity
```
(1-x^(-1))/3 = -x^(-1) (1-x)/3
```
shows that exactly one of the two values at exponent residues c and -c is a nonzero quadratic nonresidue: x is a square, and -1 is a nonsquare since p=3 mod4. Thus for exactly one t0 in {0,1}, every k=a+Lt0+2Lu has the required nonresidue character.

## Irrational rotation and bounded gaps

For this subprogression, log_p(n)=2(a+Lt0+2Lu)log_p b. Its fractional part is a rotation with irrational step theta=4L log_p b. The second leading band is precisely the interval I=[log_p 2,log_p 3), of length w=log(3/2)/log p, once n>=p. By the geometric-series proof of Weyl equidistribution of an irrational rotation, the natural density in u is w. The corresponding subset of original progression indices j has natural density w/(2^(i+1)).

Furthermore choose any integer h>=1 with 0<delta=||h theta||<w/2. Such h exists by Dirichlet approximation; e.g. take Q>2/w and h<=Q. The points {l*h*theta} for 0<=l<=floor(1/delta) have circular mesh at most delta: up to reflection they are 0,delta,...,floor(1/delta)*delta. Every translate therefore meets I. From any starting u, some u' in [u,u+h floor(1/delta)] has the required phase. In the original j progression, gaps between consecutive certified indices after the finite n<p prefix are bounded, for example by 2^(i+1)*(1+h ceil(1/delta)). The proof is one-dimensional; no unproved independence among three logarithms is invoked. For each of infinitely many i the same construction works, with a different prime p.

Example b=3,M=1,a=0: r=5,p=11,L=1,t0=1. All odd k in the second base-11 band are certified, with natural density log(3/2)/(2 log 11) in k. First such positive k is 7 (n=9^7). Example b=5: r=13,p=2731,t0=1, first such k is 15.

## Verification and limitations

Python 3.13.5/SymPy 1.14.0: the companion script checks 60 progressions, 4800 exponent congruence checks, and 327 actual second-band hits. Its deliberately bounded seed search misses 11 of 36 base/step pairs, not counterexamples to the unbounded existence proof. Independent full-degree modular resultants for 52 pairs, 7 ramified controls including n=3025,p=11 (singular), 22 nonsquare residues, all agree. 8.55s, 129200 KiB RSS. Run `python3 Yamamura/Research/power_progression_witness.py`.

Lean/lake/elan unavailable; git ls-remote failed DNS. Standard harness and Lean NOT RUN. The reciprocal sign identity and its Euler complement are kernel-compiled in `Yamamura.Research.PowerProgressionWitness`, not the full theorem. First remaining formal obligations: second-band reduction in a localization and resultant reduction/multiplicativity (including repeated roots), Euler character complement, prime divisor construction, and irrational rotation/return bound. Next `lake exe cache get; lake env lean Yamamura/Research/PowerProgressionWitness.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py`.

Remaining mathematical obstruction: choose a witness at each specified exponent k, rather than one among a bounded block. The present prime depends on the progression, not on each individual k. No uniform gap bound across bases or progressions, no density-one or full conjecture claim.
