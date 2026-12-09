# Last-band trace identity and complete 11-adic square classes

Refs #1 (target, exploration), #2, #3, #17, #35; compare concurrent #38, #40, #42. Primary role: mathematical research. Candidate; the explicit 11-adic reciprocal expansion is Lean verified, while the Frobenius-pair resultant and valuation table are not.

## Claims

Let n>1, n=1 mod 4, p odd, q=p^e<=n<pq with e>=1, A=q F_n, G_n=(X^n-1)/(X-1), D=disc(F_n). In the last leading band (p-1)q<=n<pq, write H=sum_{k=1}^{p-1} X^k/k in F_p[X]. The established normalization is A mod p=H^q and D=n q^{-(n-1)} Res(G_n,A).

1. If p does not divide n, let C be the monic Hensel factor of G_n lifting gcd(G_n mod p,H), with C=1 when the gcd is 1. Then the **exact Q_p square class** is
   [D]=[C(1) Res(C,A)].
   In particular the nonsingular last band never provides a witness (even for nonsquare n). This reduces all singularities in this band to at most p-3 nonidentity roots, with no bound on their valuation required. 
2. At p=11 in the last band (10q<=n<11q), put a=v_11(n), d=n/11^a, r=floor(n/(q/11))-110, and delta=1 if 3|n, otherwise 0. For a>0 set t=v_11(A(1)); set t=0 for a=0. Then
   v_11(D)=a-e(n-1)+(11^a-1)t+2*11^a*delta,
   and its unit square class is that of U=1 if delta=0, otherwise the table below (a representative, not necessarily the exact unit residue).
   Consequently D is nonsquare iff a is odd OR delta=1 and the table entry is a nonresidue. This includes all ramified square degrees in this band.

r:            0  1  2  3  4  5  6  7  8  9  10
e=1:          2  7  1  8  5  2 10  2  5  7   2
e>=2:        10  2  2  2  4 10  9  7  6  2  10

Thus for e>=2 every n=s^2 with s odd and divisible by 3 in the last band has a witness at 11 except precisely digits r=4,6. If 3 does not divide s there is no witness in this band. The claim is local, not a universal theorem.

## General trace identity

The coefficient relation 1/(p-k)=-1/k implies H(X)=-X^p H(1/X). Its explicit p=11 polynomial expansion is kernel-checked in `Yamamura.Research.LastBandTrace11`; the general Laurent form is not. Also H(1)=0. Writing h=(p-1)/2, the Laurent polynomial H(X)/(X^h(X-1)) is invariant under X->1/X; each symmetric Laurent polynomial is a polynomial in X+X^-1 by the recurrence for X^j+X^-j. Hence
 H(X)=X^h(X-1) T(X+X^-1), deg(T)=(p-3)/2.
For any monic reciprocal factor B of G_d over F_p, with d odd and p not dividing d, roots occur in distinct reciprocal pairs (no roots 0,1,-1). The set of pairs is Frobenius-stable. Thus
 Res(B,H)=B(1) * (product_over_pairs T(z+z^-1))^2.
Indeed each pair contributes (z-1)(z^-1-1) T(z+z^-1)^2, and the product of T-values is in F_p. The gcd with H is reciprocal and excludes 1, so its degree is at most p-3. For p not dividing n, G_n mod p is squarefree, and Hensel lifts its complementary coprime factors C and B. Res(B,A) is a unit, with residue Res(B mod p,H)^q=Res(B mod p,H). Since n=B(1)C(1), n Res(B,A)/C(1) is a unit with square reduction, so is a square in Q_p (Hensel). The square factor q^{-(n-1)} does not affect the class. This proves claim 1 even in the singular case.

## Finite 11-adic root certificates

Over F_11,
 H= -X(X-1)(X^2+X+1)(X^2-3X+3)(X^2-X+1)(X^2-X+4).
The last three quadratic factors satisfy X^30=-1, X^3=-1, X^30=-1 respectively in their quotient rings (the orders are 60,6,60). Thus only 1 and primitive cube roots can be roots of H of odd order. For d odd and 11-free, the common-root factor with G_d is exactly Phi_3 if 3|d, and 1 otherwise. The complement B_0=G_d/Phi_3^delta is reciprocal with B_0(1)=d/3^delta. The trace identity gives a nonzero residue Res(B_0,H) of unit square class d/3^delta. Note 3=5^2 mod 11.

## Cube-root calculation, all e>=1

Let z be a primitive cube root over Q_11, lying in the unramified quadratic extension (X^2+X+1 irreducible mod 11). Set w=z^q. Because 11=-1 mod 3, z^(q/11)=w^-1. Only indices divisible by q or q/11 contribute modulo 121:
 A(z) = 11*[e=1] + sum_{i=1}^{10} w^i/i
          +11 sum_{1<=j<=110+r, 11 does not divide j} w^(-j)/j (mod 121).
Here the constant coefficient q contributes precisely as stated. Computing coefficients in basis (1,w), dividing by 11 gives a nonzero pair (b,c) mod 11 for every r,e. Its norm is b^2-bc+c^2. The table above is the exact finite calculation. It proves v_11(A(z))=1, and the normalized unit of its norm has residue U. Replacing w by w^-1 does not change the norm.

## Ramified root clusters

If a>0, then e>=a+1, since e=a would force d=10 in the last band, impossible for odd d. In a splitting field, write each n-th root as z*xi with z^d=1 and xi^(11^a)=1. All xi reduce to 1. For every z, terms with 11^a|k cancel exactly in A(z*xi)-A(z), and every other term has coefficient valuation >=e-a+1 and xi^k-1 has positive valuation. Thus
 v_11(A(z*xi)-A(z)) > e-a+1.
This is a strict inequality including repeated-root reductions; no simple-root Hensel argument is being applied to ramified roots. In particular for the cube roots all A(z*xi)/A(z) reduce to 1, since v(A(z))=1. Their product over the two z and all xi is rational over Q_11 and reduces to 1, hence is a square unit. The cube cluster resultant has valuation 2*11^a and unit class U because 11^a is odd. (For a=0 it is just the unramified norm.)

For z=1 we need t<=e-a+1, proved below. Then all A(xi)/A(1) reduce to 1; the product for xi!=1 is a square unit by Hensel, and A(1)^(11^a-1) is a square since the exponent is even. Its valuation is (11^a-1)t.

The remaining exact monic factor B of G_n has reduction B_0^(11^a), after removing G_{11^a} and, when delta=1, X^(2*11^a)+X^(11^a)+1. This follows by reducing X^n-1 and the indicated exact factors in F_11 and cancelling. Consequently Res(B,A) is a unit, reducing to Res(B_0,H)^(11^(a+e))=Res(B_0,H). Its unit class is d/3^delta. Multiplication with the prefactor n q^{-(n-1)} and both clusters proves claim 2, using that 3 is a square unit.

## Complete finite harmonic tree for this leading band

Write h_j=sum_{k<=j} 1/k and h_{11j+r}=h_j/11+U_{11j+r}, U=sum_{11 does not divide k<=11j+r} 1/k. U is 11-integral; at r=0 it is zero mod 11. Whenever v(h_j)<=0, every child has valuation v(h_j)-1<0. Hence every positive node in the leading-digit-10 subtree descends through positive nodes starting at 10. The following list is exhaustive (each child r=0,...,10 computed):
 depth 1: 10, valuation 2
 depth 2: 110,113,117,120, all valuation 1, normalized units 6,6,8,6
 depth 3: 1291,1293, valuation 1, units 8,3
 depth 4: 14205,14207, valuation 1, units 9,6
 depth 5: empty.
The finite replay uses residues starting mod 11^8, reducing precision by one at each division, and confirms nonzero representatives. Since d has the same leading digit 10 and is odd, either v(h_d)<=0 or v(h_d)=1 with h_d/11 not congruent to -1. The r=0 recurrence gives v(h_{11^a d})=v(h_d)-a for a>=1: at the first division the valuation is <=0 and U=0 mod 11, and subsequently the valuation strictly decreases. If a>=2 or v(h_d)<=0 then this is negative, so v(1+h_n)=v(h_d)-a. In the only possible valuation-zero case (a=1, v(h_d)=1), the listed units rule out cancellation in 1+h_n. Therefore t=e+v(h_d)-a<=e-a+1 in all cases. This establishes the claimed bound without conjecturing finiteness of the full harmonic tree or making an unrestricted ramified parity assertion (compare #42).

## Infinitely many witnesses in the difficult dyadic quarter

For e>=2 and r=3, the interval [113*11^(e-1),114*11^(e-1)) has growing square-root length. Every sufficiently large such interval contains s=3 mod 6, so n=s^2 is an odd square divisible by 3. The table entry 2 is a nonresidue. At e=3 the interval [13673,13794) is strictly inside the dyadic third quarter [12288,14336); the example 117^2=13689 is in both. Irrationality of log(11)/log(2) implies arbitrarily large t with 11^t/2^k tending to 1 (elementary Dirichlet approximation). Scaling the seed interval by 11^t then keeps it in a dyadic third quarter with the dyadic power scaled by 2^k. The growing interval of square roots again contains s=3 mod 6. This gives infinitely many square degrees even within the difficult dyadic band, including singular 11-adic resultants for which the mod-11 test alone gives no information. It does not establish a uniform witness for all square degrees.

## Verification and handoff

Run python3 Yamamura/Research/eleven_last_band.py. Exact local replay: 605 general trace square/zero checks for primes through 43 and odd d through 101, finite root-order and harmonic certificates, 33 direct cube scalar comparisons at e=1,2,3, 9 independent complement resultant checks, 2 full quotient multiplication determinants (n=113,117), and ramified block determinants for a=1. Python 3.13.5, SymPy 1.14.0; 2.49 s, 131092 KB peak RSS. An additional direct a=2 test at n=14157 (d=117) gave root-one determinant valuation 240, unit 1; cube-block determinant valuation 242, unit 7, in agreement. First unoptimized large polynomial run timed out; scoped replay above replaces it. These are exact finite checks, not proof by sampling.

Lean/lake/elan not installed. Lean/cache/standard harness/verify.py NOT RUN. The explicit finite-log reciprocal expansion is now formalized. First remaining formal obligation: the general Laurent identity and the Frobenius-stable reciprocal-pair resultant identity; then finite F_11 factor/norm table and harmonic subtree, strict ramified difference inequality and square-unit lifting. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No formal or linked status claimed. Keep Target, graph, route unchanged. The global obstruction remains choosing an adaptive witness for every surviving square degree; the general last-band formula can guide further exact singular tests but also shows that nonsingular last-band witnesses are impossible.

Reference: Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, https://math.colgate.edu/~integers/z39/z39.pdf; related repository PRs listed above. No claim of external originality.
