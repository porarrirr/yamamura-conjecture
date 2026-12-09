# Exact cyclotomic CRT defect and a single-cokernel large-prime route

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550157580 and scope update https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550265824), #253/#373/#386/#391/#396/#397/#402/#404/#409/#410/#412. Primary role: mathematical research. Credit #402 and concurrent #403/#405/#408–#410 for the alternating invariant-factor compression, and #409 for the inverse denominator sandwich with factor n. The distinct delta is the exact CRT defect Smith structure, its support and sharper annihilator bound under the action of the ACTUAL harmonic polynomial, and a single-cokernel prime-to-n reduction. This does not establish a universal witness, a new solved degree or a square-gap estimate.

## 1. Actual CRT lattice and its exact local Smith factors

Let n>1 be odd, G=(X^n-1)/(X-1), D={d>1:d|n}, L=lcm(1,...,n), A=L F_n. Write O=Z[X]/G, B=direct sum_d Z[X]/Phi_d. The natural map i:O->B is injective and has finite cokernel T (rational CRT). Its full p-primary invariant factors are as follows. For p|n put a=v_p(n), r=n/p^a. For each 0<=j<a, there are cyclic factors of order p^(a-j), with multiplicities
    r-1                       (j=0),
    r*phi(p^j)                 (1<=j<a).
For p not dividing n there is no defect. In particular
    exp(T)=n/q if n is a power of the single prime q;
    exp(T)=n otherwise.
The convention for n=q is exp(T)=1.

Proof. Work over an unramified extension of Z_p containing the rth roots of unity. Such an extension exists since p does not divide r; it is faithfully flat, and preserves the valuations of Smith invariant factors. Distinct tame roots separate by comaximal ideals (their differences are units). In the block x=z*y at each tame root z, the domain is the p-power group ring with polynomial y^(p^a)-1, except that for z=1 the factor y-1 is omitted. The codomain is the product of the corresponding cyclotomic orders in y. To compute the CRT matrix for the full p-power block, divide every polynomial by the monic top factor Phi_(p^a). In the basis given by remainder and quotient, evaluation in the top ring is the identity on the remainder, while evaluation of the quotient times Phi_(p^a) at every lower root is multiplication by p, since Phi_(p^a)(y)=sum_(i=0)^(p-1)y^(i*p^(a-1))=p there. Integral row elimination removes the lower evaluation of the remainder. Thus the matrix is equivalent to I_phi(p^a) direct sum p times the CRT matrix at depth a-1. The same argument holds when y-1 is omitted; its initial block at a=1 is already an identity. Induction gives Smith exponents a-j repeated phi(p^j) for 0<=j<=a in the full block, and the same formula with j>=1 in the omitted-identity block. Sum over r-1 full and one omitted block; ignore exponent zero. For p not dividing n, X^n-1 is separable mod p, so all cyclotomic factors are pairwise comaximal and the defect vanishes. This proves the formula and the exact exponent. In particular v_p(|T|)=r*(p^a-1)/(p-1)-a, from summing the displayed exponents. No hypothesis about the actual norm values has been substituted.

## 2. Actual harmonic action and sharpened annihilator bound

Put C=O/AO and C_D=B/AB. They are finite: F_n(z) has real part >=1-log 2>0 at each nonidentity nth root, via the integral representation in #396. Both have order P=product R_d by their actual multiplication determinants. Apply the snake lemma to multiplication by A on 0->O->B->T->0:
    0 -> T[A] -> C -> C_D -> T/AT -> 0.
The kernel and terminal cokernel have the same cardinality. Let M=exp(C_D) and N=exp(C). Every individual conductor quotient is a quotient of C, hence M|N. The exact sequence shows N|M*exp(T[A]). Also N is exactly the least positive common denominator of the coefficients of the inverse of A modulo G over Q: N kills C iff N belongs to AO, iff N A^(-1) in O. In particular N|M*exp(T), sharpening #409's nM in the prime-power case. For a prime-power n=q^a the actual reduction A mod q is a unit times X^n, so neither C nor C_D has q-support; consequently N=M and C is isomorphic to C_D (the gluing exact sequence has zero end terms).

More generally for p|n write e=floor(log_p n), m=floor(n/p^e) and H_m(X)=sum_(i=1)^m X^i/i over F_p. The actual reduction A mod p is a nonzero scalar times H_m(X)^(p^e). Let u=deg gcd(H_m,G_r), delta=1 if H_m(1)=0, else 0. On each tame block with H_m(z) nonzero, multiplication by A is invertible on its finite defect: in each cyclotomic component its reduction is a unit, and on T the same conclusion follows by the integral matrix geometric inverse or Nakayama, since X-z is nilpotent mod p on that block and A mod p is a unit plus a nilpotent. Only u nonidentity blocks and delta identity blocks can contribute to T[A]. Consequently
    v_p(|T[A]|) <= u*(p^a-1)/(p-1) + delta*((p^a-1)/(p-1)-a).
Moreover exp(T[A])_p divides p^a if u>0; if u=0 it divides p^(a-1) when delta=1 and 1 otherwise. In particular when a=1 and u=0, gluing is exact even if H_m(1)=0. This is a statement about actual harmonic gluing, not a bound on the norm's valuation. Example n=21,p=3 has H_2(1)=0, u=0, a=1, hence no CRT error at p despite nonzero norm valuations.

## 3. Direct global prime-to-n witness reduction

Use the alternating Smith integer J_C from the invariant factors of the SINGLE multiplication matrix of A on O (pad to even length if needed). By the interval counting argument of #402, J_C|N and P/J_C is an integer square. At every p not dividing n the CRT is integral, so v_p(J_C)=v_p(J_D) for the direct-sum compression of #402. At p|n let epsilon_p=v_p(P) mod 2 (which may be computed by the candidate #396 local formula, independently of this CRT theorem). Define
    V=(J_C with all primes dividing n removed) * product_(p|n) p^epsilon_p.
Then V divides both J_C and J_D, each quotient is an integer square, and V|N. The large-prime part of the actual global class therefore needs only one cyclic multiplication matrix, without factoring n's conductor norms, CRT defect or local field extension. The finite ramified parity correction is exact.

For odd square n, disc(F_n) differs from P by a positive rational square. Suppose every prime <=n is locally square. Let U be J_C with all primes <=n removed. Then disc(F_n) has squareclass U, U|N, and every prime divisor of U exceeds n. Therefore if U is not square an above-degree odd-valuation witness exists. In particular if 1<U<ell^2 where ell is the least prime >n, a witness exists; the same conclusion holds if the >n part of N is squarefree and U>1. This is only a sufficient degree-adaptive criterion; it does not supply the missing uniform lower bound U>1, squarefree exponent condition or square-gap bound. The support of any odd-valuation witness lies in the prime divisors of the exact inverse denominator N; all primes outside it are unit-only candidates. No Dirichlet/GRH assumptions or density-to-pointwise inference.

## 4. Independent verification and scope

Local Python/SymPy 1.14.0: exact integer multiplication matrices and Smith determinants at n=3,5,9,15,21,25, independently computed conductor CRT matrices at these n; all passed. Exact CRT defect exponents 1,1,3,15,21,5 respectively, inverse exponent sandwich and equal actual determinant products verified. Additional local modular Smith elimination (precision p^8) of the actual normalized polynomial at (n,p)=(21,3),(225,3),(225,5),(81,3),(63,3),(135,3),(315,3),(441,3),(441,7) passed equality of cyclic and direct Smith valuations for these controls. For (21,3) nonunit exponents are (2,3); for (225,3) eight exponents 1; for (63,3) eight exponents 2; others empty. Equality in these examples is not a universal claim. Larger exact integer Smith runs timed out and were excluded; the included checker covers the smaller exact CRT and multiplication cases. No new hard degree excluded (25 and 441 already covered). No Lean/lake/elan available; Lean 4.36.0, cache, fresh checkout, project tests and verifier NOT RUN. Draft per AGENTS.md. First formal goal: monic quotient/remainder block CRT equivalence, then unramified base change, snake lemma and harmonic action. First mathematical gap: prove V nonsquare uniformly or a strict above-degree criterion for every escaping degree, including V=1 and nontrivial squares. Fixed Target/Result/graph/STATUS/route/workflow/verifier untouched.

Replay:
    python3 Yamamura/Research/check_cyclotomic_crt_defect.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
