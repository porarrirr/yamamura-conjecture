# Exact cyclic finite differences of actual Band-2 norm characters

Refs #1 (target/exploration), scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544313512; #51/#55/#151/#186/#202/#219/#231/#234/#235/#238/#239/#247/#251/#253–#256/#260/#267/#283/#284/#289–#291. Primary role: mathematical research. The elementary Band-2 full-product test and prime-order auxiliary construction are prior results. The delta is an exact conductor-wise finite-difference support and boundary theorem, and its application to explicit prime-root boxes (not a density-one estimate or a universal proof). No GRH.

## 1. Actual norm characters and the parity matrix

Let n>1 be an odd square, L=lcm(1,...,n), A=L F_n, and R_d=Res(Phi_d,A) for d>1 dividing n. Each R_d is a positive integer by conjugate pairing and nonvanishing of F_n on the unit circle (#151). Using rational rather than integral norm factors changes each by L^phi(d), a square. By #151/#202 the rational discriminant has the squareclass of the product P=prod R_d for odd square n.

Let p>=5 be prime, e>=1, 2p^e<=n<3p^e, p not dividing n. Reduction of p^e F_n is X^(p^e)+X^(2p^e)/2 in F_p[X]. Since the p^e-power map permutes the primitive d-th roots, their product is 1 for odd d>1 and phi(d) is even, we have
\[
R_d \equiv (L/p^e)^{\phi(d)}2^{-\phi(d)}\Phi_d(-2)\pmod p .
\]
In particular, whenever Phi_d(-2) is nonzero modulo p its character is exactly the character of the actual norm, not an auxiliary private-valuation transfer. Suppose z=-2 mod p has exact odd prime order r, with r not dividing n, and p=3 mod 8. Then every Phi_d(z) is a unit since z^d !=1. Hence all the actual R_d are p-units.

Use F_2-valued quadratic character lambda_p on F_p^*. Let V=(v_t(R_d) mod 2) have rows indexed by rational primes t, columns by d. If P is square, V*1=0. The actual local character row is
\[
c_d=\lambda_p(R_d)=\sum_{t\ne p}\lambda_p(t)V_{t,d}.
\]
Thus c*1=0 is necessary under the global square assumption. This uses all prime rows, including primes >n, and does not assume isolation of any odd valuation. In particular if c*1=1, at least one row with lambda_p(t)=1 has odd total parity. This is a contradiction to global cancellation, not simply an abstract rank condition. We cannot exclude every possible V without constructing such a row or another actual witness.

## 2. Finite-difference support and boundary theorem

Let G=<g> be a cyclic subgroup of (Z/rZ)^* of order B=2^h, h>=2, and M=B/2. For this theorem assume all prime factors of a particular conductor d lie in G modulo r. Define
\[
f(j)=\lambda_p((z^{g^j}-1)/(z-1)),\qquad j\in\mathbb Z/B\mathbb Z.
\]
There are no zero arguments. Since g^M=-1, z has odd order and p=3 mod 4,
\[
f(j+M)=f(j)+1.
\]
Indeed z^{-u}-1=-z^{-u}(z^u-1), with z a square and -1 a nonsquare. This is an exact identity of functions, not a statistical assertion.

Write d=prod_i ell_i^{b_i}, ell_i mod r=g^{k_i}, 0<=k_i<B, and J=sum b_i k_i mod B. On functions define Tf(j)=f(j+1) and D=1+T. The cyclotomic Möbius product evaluated at z is legitimate because r does not divide d. Taking its character, each inverse has the same character in F_2, and the normalization z-1 cancels (d>1). Consequently
\[
c_d=\left(\prod_i(1+T^{-k_i}) f\right)(J).
\]
All displayed c_d refer to the actual R_d by Section 1.

* If some k_i=0 (ell_i=1 mod r), then c_d=0. This removes **every** mixed conductor containing that prime from the character row, with no restriction on exponent, norm height, or shared prime support.
* Otherwise put W=sum_i 2^{v_2(k_i)}. If W=M then c_d=1. If W>M then c_d=0.

Proof: in characteristic two, D^M=1+T^M, so D^M f=1 and D^{M+1}f=0. For k_i=2^u v with v odd, 1+T^{-k_i} is D^{2^u} times a Laurent polynomial whose value at T=1 is 1, by factoring 1+T^v (and extracting a unit power of T). The product is D^W times a Laurent polynomial of value 1 at T=1. At W=M it acts on the constant 1 by that value; at W>M it annihilates f. This proves the asserted boundary and vanishing without calculating a high-conductor norm.

For p=11,r=5,g=2, the full unit group has B=4, M=2 and f=(0,1,1,0). Thus every conductor containing a prime 1 mod 5 is neutral. A sole distinct prime 4 mod 5 gives character bit 1 for all powers. Two distinct primes each 2 or 3 mod 5 give bit 1 for every choice of exponents. All nonneutral conductors of weight above 2 have bit 0. For one prime of residue 2 or 3, the bit is given by the displayed f and the exact difference formula. This classification covers arbitrarily large d and concerns characters, NOT individual odd valuations.

These rules are complementary to #253/#254 (root-population bounds at a shared valuation prime) and #260/#267 (degree-prime character filters). They describe an entire row of characters of actual norm factors at a nonsingular Band-2 prime, including high and mixed conductors. #255/#256 remain valid: neutral characters do not mean absent odd valuations.

## 3. Full contradiction for explicit infinite composite-square subfamilies

Fix an integer a>=1, put h=v_2(a)+2, B=2^h, M=B/2. Choose an odd prime divisor r of the Fermat number 2^M+1. Then ord_r(2)=B, so r>=5, g=2 mod r generates G of order B. Choose a prime p=3 mod 8 dividing E=(2^r+1)/3. Such p exists: v_3(2^r+1)=1 by LTE (r>3 prime), E is odd and E=3 mod 8. Every prime divisor p of E differs from 3 and has ord_p(-2)=r, since (-2)^r=1 and -2!=1 mod p. As -2 is a square (odd order), p=1 or 3 mod 8 by quadratic reciprocity. Their product E=3 mod 8 forces at least one of the latter with odd exponent. In particular p>=11 and p!=r (Fermat's theorem gives 2^r+1=3 mod r). No primality of a Fermat number is assumed.

Let q be an odd prime with q=2 mod r, q!=p,r. Let u be an odd positive integer all of whose prime factors are 1 mod r and different from p. Set s=q^a u and n=s^2. Suppose for some e>=1 that
\[
2p^e\le n<3p^e .
\]
Then every conductor d containing a prime factor of u has c_d=0 by Section 2. The remaining conductors are q^j, 1<=j<=2a. Their characters telescope:
\[
\sum_{j=1}^{2a}c_{q^j}=f(2a)+f(0)=1
\]
because 2a=M times an odd integer, and f(0)=0. (Equivalently n=-1 mod r, so the existing full-product Band-2 test is negative.) Hence the actual matrix row c has odd sum, contradicting V*1=0. In particular
\[
\prod_{d\mid n,d>1} R_d\notin\mathbb Q^2,\qquad
\operatorname{disc}(F_n)\notin\mathbb Q^2.
\]
All complementary factors are p-units with positive character, so arbitrary odd-valuation cancellation at other primes cannot save the global square assumption. No GRH, no upper bound on conductor degree, and no assumption of squareclass independence is used. This is a factorwise strengthening of the already-known full-product criterion, not a new general local resultant identity.

### Infinitely many hard-quarter members, with no exceptions inside the boxes

For fixed p, irrationality of log_2 p follows from unique factorization. Infinitely many e have a dyadic scale 2^k with
\[
(25/16)2^k<2p^e<(13/8)2^k.
\]
The whole interval I_e=[2p^e,(17/8)p^e] lies in Band 2 and strictly inside [ (3/2)2^k,(7/4)2^k), since (17/16)(13/8)=221/128<7/4.

1. For u=1 and any fixed a>=2, choose q prime in the fixed reduced progression 2 mod r in the interval obtained by taking 2a-th roots of I_e. Its ratio of endpoints is the fixed number (17/16)^(1/(2a))>1. The classical prime number theorem in arithmetic progressions gives arbitrarily many such q for sufficiently large chosen e. Every such n=q^(2a) is a hard-quarter nonsquare discriminant and s=q^a is composite.
2. For any fixed a,b>=1, choose u=ell^b with ell prime 1 mod r. Both q and ell can tend to infinity independently in explicit boxes: write S=sqrt(2p^e), take q in [S^(1/(2a)),(1+delta)S^(1/(2a))] and ell in [S^(1/(2b)),(1+delta)S^(1/(2b))] with a fixed delta>0 satisfying (1+delta)^(2(a+b))<17/16. PNT in each fixed progression gives arbitrarily many choices of each prime. Their residues differ, so they are distinct even if the intervals overlap. For every pair, n=q^(2a)ell^(2b) belongs to I_e and the above theorem applies. Thus there are entire two-variable prime boxes of hard-quarter nonsquare discriminants, without density-zero exceptional parameters inside those boxes. Taking a=b=1 gives s with exactly two distinct prime factors.

More generally u may have any number of neutral prime factors. The exact interval and congruence hypotheses matter. This is NOT a theorem covering all n=q^(2a), all two-prime squares, or all hard-quarter odd squares. #51/#55/#60/#263/#269/#289 provide different progression/density results; #291 gives fixed-seed inflation families. Here the primes in a root can vary simultaneously, and all mixed factors involving the neutral primes have explicit trivial character. The existence of infinitely many hard quarters above needs only a single irrational rotation and PNT in fixed progressions, not any unproved joint logarithmic independence.

## 4. Evidence, reproducibility and handoff

Hosted V8 exact arithmetic replay of the submitted checker passed 9,538 conductor difference comparisons (7,999 for r=5, p=11 and 1,539 for r=17, p=43691), including neutral, boundary and vanishing cases; 14 independent modular actual polynomial resultants with coefficients of p^e F_n constructed directly, and three exact hard-quarter certificates. The prime-power case (q,a,p,e)=(3929,2,43691,3) gives n=238302234835681; the two-prime case (q,ell,a,p,e)=(3,211,1,11,5) gives n=400689. The small prime-square control (647,1,11,5) gives n=418609. These are controls, not newly covered finite degrees relative to other PRs. The large examples use the proved reduction, not evaluation of their full integer resultants.

Replay:
~~~sh
node Yamamura/Research/check_band_two_cyclotomic_differences.js
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~
Lean 4.36.0 now contains `Yamamura.Research.BandTwoCyclotomicDifferences`: kernel-reduced exact difference-vector data, seed-order and cyclic-generator modular certificates, hard-quarter/Band-2 scales for all three explicit controls, and replay dimensions. The general Möbius finite-difference identity, `D^M` boundary/annihilation theorem, actual band resultant bridge, and prime-box construction remain unformalized. Local verification: PASS exact V8 replay (9,538 conductor difference comparisons, 14 independent modular actual resultants, 3 hard-quarter certificates); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No Target/Result/proof graph/route/verifier edits. First unresolved formal goal: the Möbius character difference identity in F_2, then D^M f=1 and annihilation above M, followed by the #202 actual band bridge. First unresolved mathematical obligation: for a prescribed hard-quarter composite square not satisfying these windows/classes, construct a nonzero total actual character row or another global obstruction, including all high-conductor cancellation. The finite-difference conditions alone do not force a witness p in the required band. Keep this as exploration/candidate, not a complete proof.

## Concurrent review through PR #305

#300 independently obtains the same p=11 mixed two-active-prime sign pattern and stronger fixed-base two-prime exponent-grid coverage; credit #300 explicitly for these overlaps. #302 independently supplies a different Mersenne-order character-cut method, including higher-layer neutralization and fixed-base towers. #304 proves rank-two moving prime-square windows. #292/#293 address ramified inflation and #301/#305 address actual prime-square common support. The distinct contribution of the present note is the exact general cyclic 2-group weighted boundary W=M and annihilation W>M for arbitrary numbers of distinct conductor primes, neutralization by any residue-1 prime, and prime-root boxes with arbitrary prescribed fixed exponents, including a single varying prime q^a for every fixed a>=2. This is not a novelty claim for the common Band-2 criterion, p=11 two-active-prime pattern, general two-prime existence, or fixed-base exponent subgrids. No universal cancellation contradiction follows from these character constraints alone.

## Lean difference input

`Yamamura.Research.CyclicDifferenceInput` kernel-checks the cyclic finite-difference inputs: an exact-order `2^(h+1)` element in a field has half-power `-1` (the antipodal identity core), and in characteristic two the Frobenius collapses `(x+1)^(2^h) = x^(2^h)+1` and `(x-1)^(2^h) = x^(2^h)-1` behind finite-difference nilpotence. The cyclotomic Möbius character identity, the weighted boundary/annihilation theorem, and the actual band bridge remain unformalized.
