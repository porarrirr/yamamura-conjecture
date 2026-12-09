# Near-third short-offset certificates

Target #1, exploration, mathematical research; Lucas recurrence mod-8 algebra is Lean verified, while quadratic Frobenius/resultant arguments are not. Complements #68 (second band) and #72 (third-band recurrence); no selected route or graph change. Lean verification **not run**.

## Candidate theorem

Let n be an odd square >=81, p a prime >13 with n/4 < p < n/3, and k=n-3p. Then k is even and k>=6: k=0 would give n=3p, k=2 is impossible modulo 3, and k=4 would give 3p=(s-2)(s+2) for s=sqrt(n)>=9, which cannot be three times a prime (if divisible by 3, divide the appropriate factor by 3; both remaining factors exceed 1). Also k<p. Define integer Lucas traces U_0=2, U_1=-3, U_(j+2)=-3U_(j+1)-12U_j, and

* A_k=11(2^(k+3)+6^(k+3)-U_(k+3));
* B_k=11(2^(k-3)(3^(k+3)+1)-27U_(k-3)).

If (-39/p)=1, the Legendre symbol of the discriminant's p-integral normalized unit (before removing any extra p-powers) is (A_k/p); if (-39/p)=-1 it is (B_k/p). A symbol -1 proves nonsquareness in Q_p and hence in Q. Symbol zero is unresolved by this test, not a square certificate.

Proof: write G_n=1+X+...+X^(n-1). The discriminant identity is D_n=(-1)^(n(n-1)/2)n Res(G_n,F_n); for odd squares sign and n are squares. Since p^2>n and floor(n/p)=3, pF_n reduces to H_3(X^p), H_3=X+X^2/2+X^3/3. Over F_p this is H_3(X)^p, so Res(G_n,pF_n) mod p = Res(G_n,H_3) mod p. Multiplication of D_n by p^(n-1) removes denominators without changing its rational squareclass. Factor H_3=(X/6)(2X^2+3X+6). Let alpha,beta be the two quadratic roots, with alpha+beta=-3/2, alpha beta=3, neither 1 as p!=11. Since n-1 is even, resultant symmetry and leading coefficient 1/3 contribute a square, G_n(0)=1, so the residual squareclass is
  G_n(alpha)G_n(beta)=(2/11)(3^n+1-alpha^n-beta^n).
The discriminant of the quadratic is -39. In the split case alpha^p=alpha, beta^p=beta, giving exponents k+3. In the inert case alpha^p=beta, beta^p=alpha, giving alpha^n=27 alpha^(k-3), beta similarly. Since U_j=(2alpha)^j+(2beta)^j, multiplying the expressions by squares 11^2 * 2^(j-1), where j=k+3 or k-3 is odd, gives A_k or B_k, respectively. This proof includes repeated zeros of the resultant but does not divide by their value.

## Extra nonsingularity restriction

In the split case a zero requires a nonidentity root of G_n of multiplicative order d>1 dividing gcd(n,p-1), hence d | k+3. In the inert case, if alpha^n=1 then 3=alpha^(p+1) has order >1 dividing gcd(n,p-1), again a divisor of k+3. Therefore gcd(n,k+3)=1 excludes all zeros.

Stronger: for n=q^a with q odd prime, the inert case cannot have a zero at all. Indeed ord_p(3)>1 is a q-power, hence q|p-1. Since q is odd, q does not divide p+1, so every q-power order dividing p^2-1 divides p-1. Thus alpha would lie in F_p, contradicting irreducibility. In the split case a zero requires q|p-1 and hence q|k+3. For prime squares q^2, every candidate p in this band with 0<k<q-3 is therefore nonsingular. This does NOT prove its symbol is -1.

## Distinct squareclasses for the two Frobenius types

For k even >=6, U_j=1 mod 8 for j>=3 (check U_3=81,U_4=-63 then recurrence), so A_k=5 mod 8 and B_k=7 mod 8. Both positive by the complex conjugate product formula (the relevant product factors have modulus strictly greater than 1 before subtracting 1); both are 1 mod 3. Consequently A_k,B_k,-39,-1 are independent in Q*/Q*^2: v_3 forces exponent of -39 to vanish; mod 8 forces exponent of A_k to vanish and those of B_k,-1 equal; real sign then forces the remaining exponents zero. Dirichlet/Chebotarev thus yields relative density 1/2 of nonsquare signs among primes in each odd class modulo 4 and each Frobenius type, for a fixed k. This last density is for n=3p+k without the square restriction; it gives no pointwise conclusion and is not a prime-square density statement. The squareclass sign calculation is useful as an independent constraint on possible obstructions.

## Exact finite replay

Python 3.13.5, run:
    python3 Yamamura/Research/check_near_third_offset.py --max-root 200001 --full

Enumerates odd roots 9..200001, descending eligible primes p in (n/4,n/3), stopping at first symbol -1. Primality uses deterministic 64-bit Miller-Rabin witnesses 2,325,9375,28178,450775,9780504,1795265022. Tested 99,997 roots, one miss s=9, 199,309 prime trials. Counts split(-1,0,1)=(51027,1,50818), inert(-1,1)=(48969,48494). Maximum successful k=1390 (s=183221,p=11189977817), maximum successful prime trials=15 (s=194795). 286 independent quadratic quotient power checks, 13 full polynomial resultants with SymPy, 461 exhaustive small-band quotient comparisons; zeros in those small-band controls (s,p)=(15,61),(15,71),(21,127),(23,139). A second run to max-root 1000001 timed out; no coverage claim for that run. n=81 is only a failure of this band, not of the conjecture.

## Handoff

The Lucas recurrence congruence component is kernel-checked in `Yamamura.Research.ThirdBandRecurrence`. First remaining formal obligation: prove the trace representation and Frobenius power reduction in the quadratic quotient, then connect to normalized resultant and finite-field character. Lean/lake not present in execution environment; cache, tests, standard verifier not run. Next:
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining core: select a prime of nonsquare sign for each prescribed n, not just avoid singularities or prove density for variable n. Near-half and near-third bands are complementary, but bounded computation does not imply global coverage. Target, graph, and active route untouched.
