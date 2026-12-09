# Odd-degree Hensel strata and ramified single-coordinate witnesses

Refs #1 (target, exploration; scope comment 7549180386), #11/#56/#113/#118/#121/#122/#131/#202/#214/#218/#245/#248/#249/#283/#354/#368/#371/#372. Primary role: mathematical research. No Target/Result/graph/route edits. The proposed delta combines conductor-wise ramified parity, allowing arbitrarily deep even-degree tame factors, with a uniform truncated odd-degree gcd selection criterion. It extends the unramified single-coordinate method of #368 and the shallow ramified fibre lemma of #372; credit #113/#118/#121 for the general even-orbit observation, #56/#218/#245 for precision/lifting, and #371 for the two finite-field tables. No priority claim on those ingredients.

## Theorem 1 (conductor-wise shallow odd strata, arbitrary even depths)

Let n=s^2>1 be odd, p an odd prime <= n, e=floor(log_p n), a=v_p(n), P=p^a, r=n/P, m=floor(n/p^e), and A=p^e F_n. Let L=lcm(1,...,n), R_d=Res(Phi_d,L F_n) for d|n, d>1. Write H_m=sum_(j=1)^m X^j/j over F_p. Choose 1<=t<=e-a+1. If a>0, assume v_p(A(1))<t. No identity hypothesis is needed for a=0.

In the squarefree polynomial G_r=(X^r-1)/(X-1) over F_p, for each irreducible factor g let z_g be a Teichmueller lift of one root in the unramified field K_g of degree f_g=deg(g). Put k_g=v_p(A(z_g)). It is a nonnegative integer, independent of the choice of conjugate root. Every A(z_g) is nonzero: on the complex unit circle, (1-X)F_n(X)=1-sum_(j=2)^n X^j/(j(j-1))-X^(n+1)/n, so a zero would force equality in the triangle inequality and all the displayed powers to equal 1, hence X=1, which is not a zero. This argument also excludes vanishing at all wild roots, by algebraicity.

For i>=1 define O_i to be the monic product of the odd-degree irreducible g of G_r for which k_g>=i. Assume O_t=1. No depth assumption is made on any even-degree g.

For every D>1 dividing r, and every 1<=j<=a, the exact parity assertions are
```
v_p(R_D) mod 2 = (sum_(i=1)^(t-1) deg gcd(Phi_D mod p,O_i)) mod 2,
v_p(R_(p^j D)) mod 2 = 0,
v_p(R_(p^j)) mod 2 = 0.
```
Consequently
```
v_p(disc F_n) mod 2 = (sum_(i=1)^(t-1) deg O_i) mod 2.
```
In particular a single odd orbit g of order D with odd k_g, all other odd orbits having even valuations <t, gives a single-coordinate actual parity row at p, including when p divides n. Other (even-degree) singular orbits may have arbitrarily high valuations. The assertion concerns actual R_d, not auxiliary harmonic seeds.

Proof. The scalars L/p^e and n/p^a are p-adic units. As a+t<=e+1, every coefficient of A whose exponent is not divisible by P is divisible by p^t: its denominator index has valuation <=a-1. Thus A(X) is congruent modulo p^t to a polynomial in X^P. For each tame root z and each P-th root xi, A(z xi) congruent to A(z) modulo p^t in the integral closure. Whenever v_p(A(z))<t the valuations agree, even though the wild field has fractional valuations.

Fix one irreducible tame orbit g of exact order D>1. The product of A(z xi) over xi of exact order p^j belongs to K_g, since it is invariant under the automorphisms of the cyclotomic wild extension over K_g. It is nonzero integral, so its valuation is an integer. The product over the f_g conjugate tame roots has valuation f_g times this integer. If f_g is even it is even, irrespective of depth. If f_g is odd then O_t=1 implies k_g<t, and the valuation of the shell is exactly f_g*phi(p^j)*k_g, which is even. For D=1 the same conclusion holds by the identity assumption. Each shell is exactly the primitive p^j D root set, so summing across g proves the wild-coordinate assertions. At j=0 the exact contribution is f_g*k_g. The odd-degree contributions are counted by the displayed strata since k_g<t; every even f_g contributes even parity. This proves the formula for each D. Summing over D proves the final parity, since disc(F_n)=(-1)^(n(n-1)/2) n p^(-e(n-1)) Res(G_n,A), whose scalar is a rational square for odd square n. This proves the theorem.

## Theorem 2 (explicit finite polynomial test, with a unit branch)

O_1 can be extracted without factoring the full critical polynomial. Set C=gcd(G_r mod p,H_m), squarefree. Then
```
O_1=lcm_(1<=j<=m-1, j odd) gcd(C,X^(p^j)-X).
```
Indeed an irreducible factor of degree f divides X^(p^j)-X iff f|j. The upper bound m-1 holds since X divides H_m and is not a root of G_r. This is valid with repeated factors of H_m. G_r mod C and the Frobenius powers can be evaluated by binary remainders. Also A mod p = H_m(X^(p^e)), and H_m has prime-field coefficients, so it has exactly the same zero set as H_m.

For i>=1, given O_i, take its unique monic Hensel factor lift of G_r modulo p^(i+1) (r prime to p), denote it h_i. The class A mod h_i is divisible by p^i coefficientwise, because all lifted factors have valuation >=i in their unramified components. Divide its canonical representative by p^i, reduce modulo p, call the polynomial c_i. Then O_(i+1)=gcd(O_i,c_i). This division and reduction is independent of representatives modulo p^(i+1). The statement follows by reducing each unramified component to its residue field. The coefficient calculation for A modulo p^k uses only j divisible by p^(e-k+1) for k<=e+1, together with the constant p^e (included if k=e+1). In particular the number of nonconstant terms needed is <p^k. This is a finite, degree <=m-1 singular test for a given p,t, not a bound on the cost of prime selection. In the unramified case, arbitrarily higher precision can be used as well by retaining all terms.

For a complementary unit test, use E_i defined as O_i but including all degrees, with E_0=G_r mod p. If E_t=1 and the same identity assumption holds, all tame evaluations are shallow. For each i=0,...,t-1 put S_i=E_i/E_(i+1) and C_i equal to the reduction of A/p^i on the lifted S_i algebra. Then define
```
V=sum_(i=1)^(t-1) deg E_i,
U=prod_(i=0)^(t-1) Res(S_i,C_i) in F_p^*.
```
Empty factors give 1. These are respectively the valuation and the residue of the normalized unit of the tame critical product. To see this, multiply the evaluations in each unramified component after dividing by p^i; the finite field norm is the stated resultant. For the full critical product all wild/tame ratios reduce to 1; their Galois invariant total is in 1+p Z_p, a square. The tame product occurs with exponent P, odd, and the identity A(1) occurs with exponent P-1, even (omit the latter when a=0). The scalar relating the discriminant to the product is square. Thus the actual local square class is nonsquare iff V is odd or the Legendre symbol (U/p)=-1. Even-degree factors can be ignored for the valuation-only test of Theorem 1, but not for the unit test: finite-field norms of units in even-degree fields need not be squares.

For t=1 in the nonsingular case, this recovers the #202 residue test (including ramified n if H_m(1) is a unit). This is not a new proof of the existence of a suitable p.

## Explicit extension of #371 to ramified n

At p=11, in bands m=6,8, #371 gives irreducible harmonic factors of degrees f=5,7 and exact root orders T=80525,9743585, respectively. H_m(1) is nonzero modulo 11 in each case. The first divided residue is nonzero for all 11 second digits when e>=2. The independent small ring replay checks those facts for the e>=2 case. The activation condition T|r is equivalent to T|n, since T is prime to 11. Equivalently D0|s where D0=16105 or 9743585 respectively.

Neither band contains an odd square at e=1. For a square n in either band, a<=e-1: otherwise n would equal m*11^e, not a square. Thus t=2 is allowed; if the orbit activates its valuation is exactly one, and all other tame roots are units. Applying Theorem 1 (or its exact shallow valuation proof) shows for all such squares, now **including 11|s**,
```
v_11(disc F_n) = a-e(n-1)+11^a*f*[D0|s].
```
If activated, the actual parity row has exactly one nonzero coordinate, indexed by T (not D0); all other tame conductors are units, and all wild conductors have even valuations. More precisely v_11(R_T)=f and v_11(R_(11^j T))=f*phi(11^j) for 1<=j<=a. All other R_d are units. This yields nonsquareness without global collision arguments.

Exact hard-quarter ramified examples from the replay:
- m=6, e=13, s=14703865, n=216203645938225, a=2, b=2, normalized valuation v_11(disc)+e(n-1)=607.
- m=8, e=19, s=22186143045, n=492224943213201872025, a=2, b=0, normalized valuation=849.
For both bands the same density-of-irrational-rotation argument as #371 yields infinitely many hard-quarter examples with a=2 and D0|s: choose a positive-width subinterval of the band fitting a hard quarter at infinitely many e, then choose odd multiples of 11 D0 not divisible by 121 in the growing square-root interval. This is not a claim of new overall degree coverage relative to other PRs.

## Remaining pointwise existence problem (unconditional reduction)

For every prescribed hard odd square n, it would suffice to prove existence of an odd prime p<=n and 1<=t<=e-a+1 satisfying the identity condition when a>0 and either:
- O_t=1 and sum_(i=1)^(t-1) deg O_i is odd; or
- E_t=1 and the pair (V mod 2,(U/p)) is not (0,+1).

All polynomials, activation orders and divided residues here are specified by n,p and a bounded digit prefix. This reduces a pointwise witness theorem to an explicit adaptive prime-and-precision selection problem, with no reference to pairwise collisions of global cyclotomic norms. If all candidates fail then for every prime either an unresolved odd stratum remains, the odd strata have even weighted degree, the identity fails to be shallow, or all fully resolved local unit tests have positive character. No contradiction from these alternatives has been established. The sufficient universal selection assertion itself has not been proved; it may be too strong, since it excludes deeper ramified phenomena and p>n. In particular #248's n=49 example rules out relying only on the odd-valuation branch for primes <=n. No GRH used.

## Verification and handoff

Python 3.13.5 / SymPy 1.14.0 (executed checker blob 69348a5a740418ab4596352d367fd13894e977ed): independent ring replay passed two irreducibility/order checks, 22 second-digit first-lift checks, two exact ramified hard-quarter examples. The checker verifies finite arithmetic, not full rational discriminants. Lean 4.36.0 now compiles `Yamamura.Research.RamifiedOddOrbitStrata` with no `sorry` or added axioms: kernel-checked weighted layer multiplication, even orbit/shell parity cancellation, exact sixth/eighth ramified hard-band certificates, odd normalized valuations, and replay dimensions. Hensel component evaluation, integral wild-shell norms, conductor parity formula, finite-ring gcd strata, unit tests, actual discriminant bridge, and adaptive prime-and-precision selection remain unformalized. Local verification: PASS Python/SymPy checker (2 irreducibility/order checks, 22 first-digit checks, 2 exact ramified hard-square examples); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First formal gap: construct the Hensel component evaluation and integral wild-shell norm in Mathlib, then connect the conductor parity formula to the existing discriminant bridge. Draft per AGENTS.md. Replay:
```sh
python3 Yamamura/Research/check_ramified_odd_orbit_strata.py
lake exe cache get
lake env lean Yamamura/Research/RamifiedOddOrbitStrata.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

## Lean verification status

`Yamamura.Research.RamifiedOddOrbitStrata` now compiles under Lean 4.36 and is kernel-checked: layer telescoping `layers f k = f·k`, even-degree/even-shell valuation parity vanishing, and the exact band-six/eight hard-square certificates with odd valuation parities. Registered as graph node `ramified-odd-orbit-strata-input`. The Hensel component, wild-shell norm parity bridge, and finite parity test strata remain unformalized.
