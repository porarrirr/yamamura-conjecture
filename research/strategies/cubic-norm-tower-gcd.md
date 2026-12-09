# Cubic cyclotomic tower norms and exact cancellation audit (candidate)

Refs #1, #69, #70; target, exploration; primary role mathematical research; the cubic norm determinant identity is Lean verified, while field-norm transitivity is not. Independent extension of #69's unfinished (a,t)=(6,5) case and #70's cancellation audit. No route or graph changes.

## Exact norm recursion

For t>=1 put h=3^(t-1), Phi_t=X^(2h)+X^h+1 and K_t=Q(zeta_(3^t)). Reduce integer polynomials by X^(3h)=1 and X^(2h)=-1-X^h. For t>1 write a reduced polynomial as A(X^3)+X B(X^3)+X^2 C(X^3). Set z=zeta_(3^t), y=z^3. The extension K_t/K_(t-1) has degree three and basis 1,z,z^2. The determinant of multiplication by A(y)+z B(y)+z^2 C(y) in that basis has columns (A,B,C), (y C,A,B), (y B,y C,A). Its value is
N=A^3+y B^3+y^2 C^3-3y ABC.
Hence reduce N modulo Phi_(t-1), repeat down to t=1, and take the exact quadratic norm a^2-ab+b^2. By transitivity of field norms this is precisely Res(Phi_t,P), including P=0. All arithmetic is integer; no approximations or prime factorization. `Yamamura.Research.CubicNormTower` kernel-checks the determinant expansion only, not the entire field-norm argument.

## Block resultant application

For n=3^a, L=lcm(1,...,n), 1<=t<a, s=3^(a-t), M=n/s, define
C0(Y)=L+sum_(h=1)^M (L/(s h))Y^h,
C1(Y)=sum_(h=0)^(M-1) (L/(1+s h))Y^h.
If p>n and ord_3(p)=b, t=v_3(p^b-1)<a, then the primitive root z of order 3^a has relative degree s over F_p(z^s) by LTE. If F_n(z)=0, expansion in the independent basis 1,z,...,z^(s-1) forces C0(z^s)=C1(z^s)=0. Consequently p divides both integer resultants with Phi_t. Remove all factors supported on L from their gcd (repeated division by gcd with L). A remainder 1 excludes every such p, without any upper cutoff. The interpolation lemma of #69 excludes 2(a-t)>=a.

Exact replays, each stripped gcd 1: (a,t)=(3,2),(4,3),(5,3),(5,4),(6,4),(6,5),(7,4),(7,5),(7,6). The last four include the unfinished (6,5) and all admissible nontrivial nonsplit tower cases for a=7. In particular for n=729 and 2187 every p>n with a primitive-norm odd valuation must be 1 mod n: the preceding calculation forces t>=a and the unramified residue-degree formula forces b=1 (b=2 would give even valuations). This says nothing about collisions at completely split primes.

## Full cross-level audit

For n=243,729, put P=L F_n and R_j=Res(Phi_j,P), 1<=j<=a. All R_j are positive, as conjugate factors pair. Strip every prime <=n from each R_j to get S_j. Exact computations give pairwise coprime S_j and each S_j a nonsquare. Bit lengths:
* n=243: 703,2123,6370,19108,57325.
* n=729: 2095,6278,18863,56590,169769,509306.

Thus every level has an odd-valuation prime >n absent from all other levels. This is a stronger finite certificate than merely checking that the full product is a nonsquare. For odd n, F_n'=G_n=(X^n-1)/(X-1), and disc(F_n)=(-1)^(n(n-1)/2) n Res(G_n,F_n). Since n=729 is a square, sign positive and L^(n-1) a square, any private odd prime certifies the desired nonsquare discriminant. For n=243 the sign already suffices. This confirms n=729 by an independent exact global certificate, not a new infinite family. In fact the script independently tests the full positive product R_j as nonsquare for both.

## Verification

Python 3.13.5 / SymPy 1.14.0: 32 independent signed-polynomial comparisons with SymPy resultants, 9 block gcds, 11 private nonsquare cofactors and two full-product checks passed. Individual (6,5) block norms have 169769 and 169768 bits; (7,6) has 1528303 and 1528302 bits, about 13 seconds in the initial run. Replay python3 Yamamura/Research/cubic_norm_tower.py. No Lean/lake/elan found; cache, Lean, unit tests and standard verifier NOT RUN. `cubic_det` is now formalized; next formal goal is basis determinant identification and norm transitivity. Next: lake exe cache get; lake env lean Yamamura/Research/CubicNormTower.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.

Remaining obstacle: uniform elimination of cross-level parity cancellation for arbitrary a, or a different global nonsquare proof; exact finite gcds do not imply uniform coprimality. Especially #62 already refutes general cross-level isolation for composite square degrees. Do not promote these computations to a proof graph edge or the conjecture endpoint.
