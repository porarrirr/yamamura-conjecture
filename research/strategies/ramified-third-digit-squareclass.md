# Complete wild-fibre square classes from three fractional digits

Refs #1 (target, exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549316392), #202/#214/#248/#283/#354/#368/#371/#372/#374/#378/#380/#384/#387/#388/#391/#392. Primary role: mathematical research. The concurrently published #384 supplies the first fractional digit and the twisted block recurrence; #387 supplies the boundary-inclusive transfer and compressed tame matrix. The delta here is the **previously unresolved zero of the first fractional digit** and the resulting explicit unconditional local formula at every ramified conductor. Concurrent #388 independently proves the stronger general normalized-unit residue 1 via an Eisenstein basis, and computes wild valuations from a full remainder. Credit #388 for the unit theorem; our additional contribution is a closed three-case valuation formula using only tame depth and finite logarithm, avoiding wild remainders. #391 independently gives tame GCD filtrations, usable with this correction. No universal prime selection or final theorem is claimed.

## Theorem (paper proof, any odd prime and any band)

Let n=s²>1 be odd, p odd, a=v_p(n), r=n/p^a, e=floor(log_p n) (e=0 allowed), A=p^e F_n. For a>0 and 1<=j<=a, let z be a tame root of unity of order dividing r in an unramified extension K, and xi a primitive p^j-th root. Normalize v(p)=1. Put eta=z^(p^(j-1)), Q=eta^p, pi=xi^(p^(j-1))-1, phi=(p-1)p^(j-1), and H(X)=sum_(b=1)^(p-1) X^b/b in F_p[X]. For z!=1 write T=e+a-2j+2. All bars below are residue-field elements.

Define lambda(z) as follows (independent of j by Frobenius):
* 1 if H(bar eta)!=0;
* 2 if H(bar eta)=0 and bar eta^p!=bar eta;
* 3 if H(bar eta)=0 and bar eta^p=bar eta.

Then exactly v(A(z xi)-A(z))=T+lambda/(p-1), with a common leading coefficient C in the residue field for all primitive xi after dividing by p^T pi^lambda. For z=1, put T=e+a-2j+1, lambda=1; the same exact valuation holds. In every case 0<lambda/(p-1)<1: when p=3 the finite logarithm is X(1-X), so its only nonzero root is 1 and only lambda=1 occurs.

### Proof for z!=1: expand the entire top block

Only denominator indices p^k b with p not dividing b and k<j survive in the difference. Group b=b0+B i with B=p^(j-k), 1<=b0<=B, p not dividing b0, 0<=i<M=n/p^j. The grouped sum is S=sum_i Q^i/(b0+B i), because both the z powers and xi differences have the indicated periodic structure and Q^M=1. Q-1 is a unit. Put S_l=sum_i Q^i i^l; S_0=0. The identity (Q^(-1)-1)S_l=sum_(h<l) binom(l,h)S_h - Q^(-1)M^l for l>=1 proves M|S_l by induction in the unramified ring. In particular S_1=M/(Q-1). The convergent expansion of 1/(b0+B i) therefore gives
    S = -B M/(b0²(Q-1)) mod p^(v(B)+v(M)+1).
For each k<=j-2 its whole contribution has valuation at least e+a-2k+1/phi(p^(j-k)) >= T+2+1/phi(p^(j-k)), strictly beyond T+3/(p-1) for p>=5. For p=3 it is beyond T+1/(p-1). For k=j-1, B=p and b0=1,...,p-1, the expansion gives
    A(z xi)-A(z) = -p^T r/(Q-1) sum_(b=1)^(p-1) eta^b ((1+pi)^b-1)/b² + error,
where v(error)>=T+1+1/(p-1). This is the #384 first-digit formula with the entire top block retained. For p>=5 the error is strictly beyond the third fractional digit. In the polynomial in pi, the first three coefficients modulo p, excluding the common unit -r/(Q-1), are
    C1=H(eta),
    C2=(S(eta)-H(eta))/2,
    C3=(J(eta)-3S(eta)+2H(eta))/6,
where S(X)=sum_(b=1)^(p-1) X^b=(X^p-X)/(X-1) and J(X)=X S'(X). These identities are the binomial coefficients divided by b². If H vanishes and eta is nonsplit then S(eta)!=0, hence C2!=0. If H vanishes and eta is split then S(eta)=0, while J(eta)=-eta/(eta-1)!=0, so C3!=0. Earlier vanishing residue coefficients have an extra integral p, hence cannot compete with the claimed digit. Later terms have greater valuation. For p=3, H=X(1-X) and the first digit suffices (no division by 6). Thus the formula resolves every nonidentity fibre, even the finite-logarithm zero left open in #384.

### Identity fibre (independent Taylor proof)

Write h=xi-1, v(h)=1/phi. From A'=p^e G_n and G_n(1+h)=sum_(k=1)^n binom(n,k)h^(k-1), obtain
    A(1+h)-A(1)=p^e sum_(k=1)^n binom(n,k) h^k/k.
Since k binom(n,k)=n binom(n-1,k-1), the k-term has valuation >= e+a-2v_p(k)+k/phi. The unique minimum is k=p^j: if v_p(k)<j the lower bound exceeds e+a-2j+2; otherwise set b=v_p(k)-j>=0 and use p^b>=2b+1 to compare k/phi>=p^(b+1)/(p-1), strictly beating the candidate if b>0 or k>p^j. At k=p^j the bound is attained since binom(n-1,p^j-1)=1 mod p by the lower j base-p digits (or (1+X)^(n-1) mod p). Hence v=e+a-2j+p/(p-1)=T+1/(p-1). This also identifies the leading term with h^(p^j), which is convenient for its norm.

## Exact valuation, parity and unit of every wild shell

All tame evaluations A(z) are nonzero: for a complex root z of unity !=1, Re F_n(z)>=1-log 2>0 from F_n(z)=1+ integral_0^1 (1-u^n) z/(1-u z) du when z^n=1; A(1)>0. Algebraicity transfers nonvanishing. Let c_z=v(A(z)), an integer, and T_j(z) the threshold above. The exact valuation of A(z xi) is
    c_z                       if c_z<=T_j(z),
    T_j(z)+lambda(z)/(p-1)   if c_z>T_j(z).
No equality of the competing valuations is possible. For each tame Frobenius orbit O of degree f, let B_j(z)=prod_(xi primitive p^j) A(z xi), a nonzero element of K. Its normalized unit has square residue in K. In the shallow case its ratio to A(z)^phi reduces to 1 after taking the product. In the deep nonidentity case its ratio to p^(T phi) C_lift^phi prod pi^lambda reduces to 1, where C_lift is any unit lifting the *common* nonzero leading coefficient (including -r/(Q-1)). The product of pi over primitive p^j roots equals p^(p^(j-1)), since every primitive p-root occurs p^(j-1) times and prod_(primitive p roots)(root-1)=p. Thus the comparison has square normalized unit, phi even. The same argument for the identity uses the leading Taylor monomial with prod(xi-1)=p. All comparison ratios belong to K and reduce to 1; for odd p these are squares. Taking the norm K/Q_p preserves squares and multiplies valuations by f. Consequently:
    v_p(N_(K/Q_p) B_j) =
      f phi c_O                          if c_O<=T_j(O),
      f (phi T_j(O)+lambda(O)p^(j-1))   otherwise,
and the normalized rational p-adic unit is always a square. This holds even for deep odd-degree orbits with H=0, not just shallow ones. In particular a deep split zero contributes odd parity, a deep nonsplit zero even parity. Identity has lambda=1.

For each actual conductor d p^j (d|r, j>=1), sum the displayed contributions over tame orbits of exact order d. At j=0,d>1 the valuation is sum f c_O and the unit is the actual tame norm. The scalar LCM(1,...,n)/p^e changes the conductor norm only by a unit to the even exponent phi(d p^j) (so the same square class for either normalization). The discriminant prefactor n p^(-e(n-1)) is a square. Define
    W = sum_(O including identity) f_O lambda(O) # {j in [1,a] : c_O>T_j(O)} mod 2
    T_tame = prod_(z in mu_r, z!=1) A(z).
Then the **exact local square class** is
    [disc F_n]_p = [p^W T_tame]_p .
For a=0 this is the original tame product with W=0. In particular
    disc F_n nonsquare in Q_p iff
       (sum_(O nonidentity) f_O c_O + W) is odd
       OR the normalized unit of T_tame has negative quadratic character.
No global cyclotomic cancellation hypothesis and no shallow-depth condition remain. For an actual single-coordinate row, compute tame and wild conductor parities by the stated formulas; the row is a unit vector precisely when one conductor has odd parity and all others even. No assertion that every n has such a row.

## Concrete universal selection obligation

Use the factorization-free strata or Teichmueller determinant of #378/#387 on the *tame* product with arbitrarily high precision, including A(1) when ramified. One can compute c_O and normalized residues with precision above their finite depths; use the sparse denominator formula, then the displayed W correction rather than impose a ramification precision cap. The Frobenius type and finite-logarithm test are explicit finite-field predicates. Thus for any p<=n the local test is now exact, including singular ramified primes at arbitrary depth. For p>n use e=a=0 and direct integral F_n (no small-band compression promised).

A sufficient open universal statement is: for every prescribed hard odd square beyond a rigorously checked prefix, there exists odd prime p<=n for which the exact parity or unit criterion above holds. The p<=n restriction is not proved necessary; dropping it gives a local-global equivalent for positive rational discriminants, not a solution. The failure of every small-prime certificate now means actual local squareness at those primes, not lack of precision. The missing contradiction is a pointwise moving-prime existence theorem. #214 and #248 show why fixed prime sets, reflection counts and singular-only routes do not supply it; #283's GRH small-conductor block theorem is not a universal selector. No GRH used here.

## Exact checks and scope

Independent Python 3.13.5 direct primitive-cyclotomic quotient evaluations (not the top-block formula): 10 identity, 78 nonzero split, 12 zero split and 4 zero nonsplit comparisons, all passing. The zero split controls use p=59, n=1711 and p=83, n=3403 (not claimed hard squares); the nonsplit controls use primitive cube roots at p=11, including n=1089=33². For a sanity check p=37,n=12321 (a=e=2, m=9), the tame roots 1,7,9,10,12,16,26,33,34 have residues modulo 1369 respectively 589,1005,146,11,178,879,999,687,983; the unique singular root 26 has order 3 and valuation 1. Its depth is shallow at all j and every other wild shell contributes even. This already-known tower control (#387) works for n=9*37^(2h) by the same split two-layer formula, not a claim of new global degree coverage.

Lean 4.36.0 now compiles `Yamamura.Research.RamifiedThirdDigit`: kernel-checked second/third binomial coefficient identities, nonzero digit criteria, deep-shell parity, exact hard tower-control dimensions, and replay dimensions. Unramified finite logarithms, primitive wild-layer expansions, norm-unit comparisons, exact local squareclass transfer, and concrete tame/wild resultant bridge remain unformalized. Local verification: PASS independent Python direct primitive-cyclotomic quotient replay (10 identity, 78 nonzero split, 12 zero split, 4 zero nonsplit comparisons) and hard `n=12321,p=37` tower control; PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md. First remaining formal goal: lift the top-block expansion and the norm comparison, and connect to the actual discriminant. Reproduction:
    python3 Yamamura/Research/check_ramified_third_digit.py
    lake exe cache get
    lake env lean Yamamura/Research/RamifiedThirdDigit.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No fixed Target, Result, graph, STATUS, route, workflow or verifier edits.

## Lean verification status

`Yamamura.Research.RamifiedThirdDigit` now compiles under Lean 4.36 and is kernel-checked: second/third fractional digit coefficient identities `C(b,2)/b²=(1−1/b)/2`, `C(b,3)/b²=(b−3+2/b)/6`, their nonvanishing under nonzero finite-logarithm residues, and wild deep-layer parity `(f(φT+λq))%2=(fλ)%2`. Registered as graph node `ramified-third-digit-input`. The top-block expansion, wild norm unit comparison, and exact local class formula remain unformalized.
