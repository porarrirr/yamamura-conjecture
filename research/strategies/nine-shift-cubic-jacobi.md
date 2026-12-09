# Signed nine-shift character classification and dual-order primitive extraction

Refs #1 (target, exploration), #151 (band two), #188/#198/#204/#207 (related shifts), #208 (finite differences), #212 (inversion). Primary role: mathematical research. Candidate, not a verified result or a pointwise proof. The new delta is a closed odd-order formula using the cyclic quotient of order three, the matching even-order formula, and a dual-sign extraction that removes the nonprimitive obstruction for all composite minus-nine shifts.

## 1. Exact odd-order classification

For odd r>1, let B_r=Phi_r(2). Write r=3^a t, 3 not dividing t. If t>1, put S(t)=1 when t is squarefree and 0 otherwise. For q|t prime, define c(q) in Z/3Z by q=+/-5^c(q) mod18 (unique). Write t=prod q^b. Define E(t)=0 if any c(q)=0; otherwise E(t)=1 if sum (b-2)c(q) is nonzero modulo 3, and 0 if it is zero. Then

    Jacobi(19,B_r) =
      +1                         if a>=2
      -1                         if r=3
      (-1)^(E(t)+S(t))            otherwise.

In the last case t>1 and a=0 or 1.

Proof. In the Mobius product B_r=prod_(d|r)(2^d-1)^mu(r/d), all denominators are odd and prime to 19 because ord_19(2)=18. For odd d>1, quadratic reciprocity gives Jacobi(19,2^d-1)= - Legendre(2^d-1,19). Inspection of the nine odd residues mod18 gives the negative sign precisely at d=1,3,9,15,17 mod18. At d=1 the denominator is 1 and the sign is positive instead. Thus for d coprime to 3 the negative sign is c(d)=0 except for d=1; all odd d divisible by 3 have negative sign.

When a>=2 all active Mobius divisors are divisible by 3 and their number is even. When a=1 and t>1 the active divisors 3v have an even total number of negative signs and the remaining divisors v give the formula for t. The case r=3 follows directly.

For a=0 and t>1, the parity of active divisors of class zero is the constant coefficient of

    z^B prod_(q|t)(1+z^c(q)) in F_2[z]/(z^3-1),
    B=sum_(q|t)(b-1)c(q).

The sign correction for d=1 is exactly S(t). If a prime has class zero the product is zero. Otherwise use 1+z^2=(1+z)^2 and put K=sum c(q), using representatives 1 and 2. For K>=1 the powers (1+z)^K cycle with period three: 1+z, 1+z^2, z+z^2. The unique missing exponent is -K mod3. After the shift by B the constant coefficient is zero exactly when B-K=0. This proves the stated E(t).

In particular, for an odd prime q other than 3, the prime index r=q is negative precisely for q=+/-1 mod18. For a prime power r=q^b with b>=2, the sign is negative exactly when q is not +/-1 mod18 and b=0 or 1 mod3. These repeated-power classes are not confined to the inversion case of #212.

## 2. Even-order formula and both shifts

Let r>1 be odd and coprime to 3. Put A_r=Phi_(2r)(2). Write r=prod q^b and let k(q) in Z/6Z be defined by q=5^k(q) mod18. Define W_r in F_2[z]/(z^6-1) by

    W_r = prod_(q|r) (z^((b-1)k(q)) + z^(b k(q))).

Let L(W_r) be the sum of its coefficients of z^0,z^1,z^2 in F_2, and let S(r) be the squarefree indicator. Then

    Jacobi(19,A_r) = (-1)^(L(W_r)+S(r)),
    Jacobi(38,A_r) = (-1)^L(W_r).

Proof. The Mobius product now uses 2^d+1 with odd d coprime to 3. None is divisible by 19 (that would require d=9 mod18). For d>1 the denominator is 1 mod4, and reciprocity gives Jacobi(19,2^d+1)=Legendre(2^d+1,19), negative exactly for d=1,5,7 mod18, or k(d)=0,1,2. The d=1 sign is positive, so correct by S(r). This gives the first formula by multiplication. Modulo 8, A_r=3 for squarefree r and 1 otherwise, since only d=1 can contribute a factor different from 1 modulo 8. Thus Jacobi(2,A_r)=(-1)^S(r), proving the second formula.

For odd n=s^2 and n=+/-9 mod r, a prime of order r or 2r has a simple band-two character. Indeed 3(2^9+1)=81*19. For the negative shift the expression differs by the factor 2^(-9). With odd order, 2 is a square modulo p. With even order 2r, n and +/-9 are both odd, hence congruent modulo 2r. The characters are therefore

    order r:  Legendre(19,p) for either sign;
    order 2r: Legendre(19,p) for +9, Legendre(38,p) for -9.

All these formulas are nonsingular under the stated restrictions: no prime of odd order or of order 2r with 3 not dividing r can equal 19.

## 3. Exact primitive correction and dual extraction

The LTE/Mobius valuation formula (#198/#204/#208) states that if f=ord_P(2) for an odd prime P, then P divides Phi_m(2) only when m=f or m=f*P^j (j>=1); in the latter case the valuation is one. It follows directly by applying Mobius inversion to v_P(2^h-1), which vanishes unless f|h and otherwise equals v_P(2^f-1)+v_P(h/f).

For m=r or 2r, any nonprimitive P must be the largest prime divisor of r (because f divides P-1 and contains all other prime factors of r). Put u=r/P^v_P(r). The nonprimitive part of B_r is precisely P when ord_P(2)=u, and that of A_r is precisely P when ord_P(2)=2u; otherwise each is 1. In particular these two obstructions cannot occur simultaneously for the same r. Divide out the stated factor and multiply the raw Jacobi sign by its character to obtain the exact primitive-part sign. A negative primitive-part sign guarantees an odd-valuation prime with the desired exact order and character. For prime-power r=q^b with q>=5, both cyclotomic values are entirely primitive: the only possible nonprimitive order would be 1 or 2, neither of which occurs modulo q>=5. For odd order r=3 the factor is simply 7.

Crucially, when the *two raw signs are negative* for the same minus-nine index r coprime to 3, at least one of the two products is entirely primitive, so a primitive negative-character prime exists without computing the exceptional-prime character.

## 4. Deterministic minus-nine selection theorem

For every odd s>1, set n=s^2 and D=(n+9)/2. Except when D is a prime congruent to 5 mod18, there is an odd r>1 dividing n+9 and a prime p with either
  ord_p(2)=r and Legendre(19,p)=-1,
or
  ord_p(2)=2r, 3 not dividing r, and Legendre(38,p)=-1.
Moreover p has odd valuation in the corresponding cyclotomic factor. This is a candidate theorem of primitive existence, not admissibility.

If 3|s, take r=3,p=7. Otherwise D is odd and coprime to 3, and since s^2=1,4,7 mod9, D=5,11,17 mod18. Therefore the sum of the k(q) weighted by their multiplicities in D is odd.

If D has a prime factor with k=0 or 3, take r=q and the odd-order sign. If k=4 or 5, take r=q and the even-order minus-shift sign. These single-prime indices are entirely primitive. Otherwise all prime factors have classes 1 or 2. At least one has class 1. If both classes occur, take r=q_1*q_2 with one of each. If all primes have class 1, the number of prime factors counted with multiplicity is odd. If any prime occurs at least three times, take r=q^3. If at least three distinct primes occur, take r=q_1*q_2*q_3. If exactly two distinct primes occur and the exponents are at most two, the exponents must be (2,1); take r=q_1^2*q_2. All four constructions give both raw signs -1:

    chosen exponents/classes       E_3    S    L_6
    (1,1) classes (1,2)             0     1     1
    (3) class (1)                   1     0     1
    (1,1,1) classes (1,1,1)         0     1     1
    (2,1) classes (1,1)             1     0     1

Here E_3 and L_6 are the parities of sections 1 and 2; the odd sign is (-1)^(E_3+S) and the even minus-shift sign is (-1)^L_6. By section 3 at least one sign remains primitive without factorization of the cyclotomic values. The only remaining case is one class-1 prime of exponent one, precisely D prime and D=5 mod18.

This supplements #204's universal +4 candidate with a different shift and order pool. It does not claim universal novelty of degree coverage. In fact when D is prime, ANY primitive prime for r|D, r>1 is too large: r=D, p=1 mod r with p odd implies p>=2D+1=n+10. Even an available negative candidate cannot be in band two in that case.

## 5. Band-two bridge and a precise failure of pointwise coverage

For any of the primitive candidate primes satisfying 2p^e<=n<3p^e with e>=1, put Q=p^e, G_n=1+X+...+X^(n-1). The polynomial Q F_n is p-integral and reduces to (X(X+2)/2)^Q. This holds for p>=5, also when p|n. The monic resultant is multiplicative, Res(G_n,X)=1 for odd n and Res(G_n,X+2)=G_n(-2)=(2^n+1)/3. Raising to Q fixes the residue field. Hence

    Res(G_n,Q F_n) = 2^(-(n-1)) (2^n+1)/3 mod p.

Since the scalar 2^(-(n-1)) is square, the resultant is a nonsquare unit. The rational identity disc(F_n)=n Q^(-(n-1)) Res(G_n,Q F_n) has a rational square prefactor when n=s^2 is odd. It certifies nonsquareness including ramification. The Galois-group conclusion separately requires the alternating containment and integration with the fixed target.

Concrete hard-quarter example: s=645, n=416025, p=59, e=3, r=29, ord_p(2)=58, n=-9 mod29. The Euler test on 3(2^n+1)=37 mod59 is -1, and 410758<=n<616137. The degree is in the hard quarter [393216,458752). None of the shifts -4,...,4 or the half-shifts 2n=+/-1 is congruent at this same r. This is not a claim that no other prime certifies this degree.

The auxiliary statement "these signed nine-shift pools always provide a second-band witness" is FALSE even at a composite minus-nine shift in the hard quarter. At n=441, D=225 and the selection theorem supplies p=7, but its powers 49 and 343 miss the band. Exhaustive enumeration of all p>=5 and p^e in (n/3,n/2] gives only p=151,e=1,ord_p(2)=15 in the stated signed nine-shift pool; its Euler sign is +1. The second-band criterion nevertheless succeeds at p=13,e=2. Thus this is a failure of pointwise admissibility, not a counterexample to Yamamura. At n=25, n-9=16 has no odd divisor >1 and D=17 is prime, so both shifts fail for size reasons (the only p>=5 in band two is 11 and is singular).

A necessary size restriction for every candidate is 2r+1<=p<=(n/2)^(1/e). Merely proving candidate existence or bounding its order does not establish this restriction.

## 6. Exact replay and verification

    python3 Yamamura/Research/check_nine_shift_jacobi.py

Executed locally with Python 3.13.5 / SymPy 1.14.0. Final run PASS, 2.50 s / 146728 KiB peak RSS:
- 500 odd-index and 666 even-index exact Jacobi comparisons, r=3..1001, and 83 primitive-correction controls up to r=101.
- Every odd s=3..20001 tested for the selection algorithm: 9642 selected, 358 in the stated prime exception, 564 with dual raw negative signs.
- All odd s=3..200001, all primes 5<=p<=100000, all powers satisfying 2p^e<=s^2<3p^e were tested for the stated pools by exact modular square-root enumeration. 77494 signed witness tuples (s,p,e,sign), 44758 distinct roots, 10116 hard-quarter roots, 3388 ramified signed tuples. Of these, 32536 distinct roots have a witness whose same order r is incompatible with the shifts -4..4 and the two half-shifts; this does NOT measure new coverage relative to all prior PRs or other primes.
- 2 independent full finite-field resultants (n,p)=(121,43),(289,11); exact normalized residues 22 and 2. Complete n=441 obstruction replay.

The script's Git blob SHA is 6cb088d761f8d2e9e1c82eea7991cec27624924f, matched to the locally executed bytes. Fresh-checkout replay not run. Lean/lake/elan are absent from PATH, and git ls-remote failed with "Could not resolve host: github.com". Lean 4.36, cache, repository unit tests and verifier NOT RUN. The Lean module NineShiftJacobi.lean contains only elementary finite-table and dual-parity proof candidates; it is uncompiled. No declaration or edge is promoted to formal/linked.

First formal goal: compile the mod-19 Euler tables and the four finite dual-parity lemmas, then formalize the Mobius product in the cyclic group algebra, reciprocity and LTE, and connect to #151/#203's second-band result. Next commands:

    lake exe cache get
    lake env lean Yamamura/Research/NineShiftJacobi.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The remaining mathematical obligation is still to guarantee a pointwise admissible negative unit or odd valuation for each hard odd-square degree, or to find a global argument. The explicit n=441 obstruction rules out using these shifts alone, even when a different second-band witness exists. No Target, Result, graph, status, or route changes.
