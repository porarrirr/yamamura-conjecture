# Uniform singular-prime bounds in growing prime-power bands

Role: mathematical research; #1, target/exploration. Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541983489. Candidate prose proof, not kernel-verified. Extends #136 (first-power bands) to arbitrary powers, ramified primes, exact Frobenius-order-weighted norm divisibility, and a uniform growing exponent range for every odd square degree. It does NOT prove that any nonsingular prime has negative character. No changes to Target, Result, proof graph, or active route.

## 1. Exact local criterion, including ramification

Let n=s^2>1 be odd, F_n=1+sum_{k=1}^n X^k/k, G_n=(X^n-1)/(X-1), and D_n=disc(F_n). For prime p odd, e>=1, m>=2 with m<p and m p^e<=n<(m+1)p^e, put q=p^e, C=lcm(1,...,m), h_m=C sum_{j=1}^m X^(j-1)/j, and B=h_m(1).

All coefficients of q F_n are p-integral. Modulo p it equals (X h_m/C)^q, because only indices divisible by q survive. For the odd-square degree, n=1 mod 4, the derivative and resultant identity (#151) gives

    D_n = n q^(-(n-1)) Res(G_n,q F_n).

The prefactor is a rational square even when p divides n. Since G_n is monic of even degree n-1 and G_n(0)=1, Frobenius and multiplicativity give

    Res(G_n,q F_n) = C^(-(n-1)) Res(G_n,h_m) mod p.

Thus at every nonsingular prime in this band the actual discriminant has the local square class of Res(G_n,h_m) mod p; no need to assume p does not divide n. The nonsingular criterion uses a unit; a zero residue does not establish odd valuation. This uses the same algebraic bridge as #202, but cancels the rational square prefactor *before* reduction in the ramified case.

## 2. Exact singular support and weighted counting

For arbitrary odd n>1 (not necessarily square), let e>=1 and m>=2, set l=(n/(m+1))^(1/e), u=(n/m)^(1/e), W=u-l, and assume l>1. Let S be the primes p>m in (l,u] at which Res(G_n,h_m)=0 mod p. Put K=m-1.

The identity root contributes precisely when p divides both n and B, since G_n(1)=n. Write J for the number of such primes in this band.

Any other common root alpha has exact multiplicative order d>1 dividing n and prime to p. Its residue degree f=ord_d(p) satisfies 1<=f<=K. This assertion does not require separability of G_n or h_m: a root of unity in characteristic p has prime-to-p order, and its minimal polynomial divides h_m. Conversely, a common root of h_m and Phi_d for such a d is a nonidentity root of G_n. This classifies singular support including p|n.

Let R_d=Res(Phi_d,h_m), a nonzero integer: the coefficients of h_m are strictly positive decreasing, so Enestrom-Kakeya locates its roots strictly outside the unit circle. The product formula over complex primitive roots gives |R_d|<=B^phi(d).

If p supports order d with residue degree f then p^f divides R_d. Proof: multiplication by h_m on Z[X]/(Phi_d) has determinant R_d. Reduction modulo p followed by evaluation at alpha surjects onto F_(p^f), and the image of multiplication lies in its kernel. Hence rank deficit is at least f. Row and column operations lifting the finite-field operations, with p-adic unit determinants, yield at least f rows divisible by p. Therefore the determinant is divisible by p^f. This proof does not assert valuation exactly f.

For odd d define

    T_d(k)=prod_{r^a||d} gcd(k,(r-1)r^(a-1)),
    N_d(f)=sum_{k|f} mu(f/k) T_d(k).

By CRT and cyclicity of odd prime-power unit groups, N_d(f) counts residues of exact order f modulo d. Each residue has at most 1+W/d representatives in (l,u]. For each d,f the product of p^f over all supporting primes divides R_d. Union bounds now prove the explicit estimate

    |S| <= J + sum_{d|n,d>1} min(
       phi(d) log(B)/log(l),
       sum_{f=1}^K min(phi(d) log(B)/(f log(l)),
                        (1+W/d) N_d(f))).

The outer minimum uses the single resultant norm budget shared across all f. The bound holds for arbitrary exponents and bands satisfying the stated hypotheses, with explicit dependence on m. It includes ramified primes rather than discarding them.

For a convenient fixed-m bound define

    A_K(n)=sum_{d|n} K^omega(d)=prod_{r^a||n}(1+aK).

Split the divisor sum at sqrt(W log(l)). Below it use the height bound with phi(d)<=d; above it use N_d(f)<=K^omega(d) and sum over f. It follows that

    |S| <= J + O_m((1+sqrt(W/log(l))) A_K(n)).

This is a pointwise bound at every n, e, not a density statement in n.

## 3. Uniform nonsingularity for an unbounded range of exponents

Fix m>=2 and 0<c0<1/log(2m-1). For ALL sufficiently large odd square n, uniformly over integers 1<=e<=c0 log log n, the proportion of primes in the e-th m-band that are singular tends to zero. In particular every such band has many nonsingular primes for each sufficiently large square degree, including the hard dyadic quarter.

Proof of the square-specific divisor estimate:

    log A_K(n) <= (0.5 log(1+2K)+o(1)) log(n)/log log(n).

All exponents a in n are even. Fix 0<delta<1 and split at x=(log n)^(1-delta). The small primes contribute at most O_m(x log log n)=o(log n/log log n), since each a<=log n/log 3. For large primes, Bernoulli gives 1+aK<=(1+2K)^(a/2); their sum of exponents is at most log n/log x. Taking delta arbitrarily small gives the estimate, uniformly in square n.

For e in the stated range, u->infinity uniformly, l/u=(m/(m+1))^(1/e), W is comparable to u/e with constants depending only on m, and log(l) is comparable to log(n)/e. In particular l>max(m,B) eventually, so J=0.

The classical unconditional de la Vallee Poussin PNT error pi(x)=li(x)+O(x exp(-a sqrt(log x))) (see https://encyclopediaofmath.org/wiki/De_la_Vall%C3%A9e-Poussin_theorem) gives

    pi(u)-pi(l) ~ W/log(u) ~_m u/log(n)

uniformly in this range: the relative error is O_m(e log(u) exp(-a sqrt(log u)))=o(1), and l/u stays bounded away from zero. Dividing the pointwise estimate from section 2 by the prime count yields

    |S|/(pi(u)-pi(l))
      = O_m(A_K(n)(sqrt(log(n)/u)+log(n)/u)) = o(1).

Indeed log u >= (1/c0+o(1)) log n/log log n, so the first term has exponential rate at most 0.5 log(2m-1)-1/(2c0)<0 on that scale; the second is smaller. This strengthens #136 beyond e=1 and is consistent with the e=2 search in #222. For m=2 any c0<1/log 3 works; for m=3 any c0<1/log 5 works. No GRH is used. Neither the bound nor the prime count supplies the sign.

## 4. Exact nonsingularity of bands two and three below the least root prime

Let n=s^2 with s odd >1, p odd smaller than the least prime factor of s, and m in {2,3} with m<p. Then every admissible p^e is nonsingular.

Indeed p does not divide n, hence no identity root. A nonidentity singular order d has a prime factor r dividing s, and d divides p^f-1 with f<=m-1<=2. But r>p, and r,p odd imply r>=p+2; thus r cannot divide p-1 or p+1. Contradiction.

In particular, for n=r^2 with r an odd prime, ALL admissible second- and third-band primes at exponent e>=2 are nonsingular, since p^e<=n/m implies p<r. This is a universal nonsingularity statement for prime-square degrees, not a negative-character guarantee.

## 5. What remains to prove and why alternative pools do not close it

For each e,m let chi_p(n,m) be the Legendre symbol of Res(G_n,h_m) mod p, including value zero. If D_n is square then at every admissible prime chi_p is 0 or +1, including p|n. Thus for a square discriminant in the third dyadic quarter the normalized prime sum in every band of section 3 tends to +1, uniformly:

    (sum_{l<p<=u} chi_p(n,m))/(pi(u)-pi(l)) = 1-o(1).

Any pointwise bound strictly below 1 by a fixed positive margin for at least one of those bands for every sufficiently large square n would contradict this, and the exact finite form is sum chi_p < pi(u)-pi(l)-|S|. The new theorem removes singularity as a possible large-scale obstruction to such an estimate; it does not establish the estimate. Small degrees still require exact witnesses.

Integration audit:
- #151/#174/#202: second, third and general harmonic resultant bridges. #203 verifies small bands. #222 provides finite e=2 witnesses; #213/#224 provide e=1 finite scans. None proves the required negative sign for each n.
- #5/#87/#142: fixed finite local sets and short offsets in fixed bands have CRT/prime-gap obstructions. The growing-e estimate above makes no fixed-prime or short-offset assumption.
- #227: b=6 discriminants are already nonzero squares in Q_2; increasing the 2-adic precision cannot refute their local squareness.
- #225/#230: shifted cyclotomic or ratio-order candidates can have the right sign yet miss the band, with explicit n=441 and n=81 obstructions. #226/#229 give character pattern/reflection mechanisms, not simultaneous prime selection. The norm-height argument controls singularity without equating candidate existence with admissibility.
- #217/#218/#231: nonidentity and ramified valuations may supply additional witnesses, but the singular residues alone do not give valuation parity. #73/#181 show that odd valuations of separate norm factors can cancel, even with square normalized unit. The present count does not use an isolation assumption.
- #228 provides a proposed power saving in the count of possible exceptions, not their elimination. Applying that bound to the hard quarter still leaves pointwise exceptions.
- Harmonic numerator: if p>n divides L_n F_n(1), then F_n(1)=0 mod p but F_n'(1)=n is nonzero. The root at 1 is simple, not a critical root. The separate failure note gives exact hard-quarter examples where such a prime is locally square, as well as a negative-character control. This does not rule out a suitably filtered degree-dependent harmonic prime, only automatic transfer. The unresolved obligation is a joint negative-character/admissibility or odd-valuation existence theorem, not another finite scan.

## 6. Reproducibility and verification

Executed locally in Python 3.13.5, SymPy 1.14.0:

    python3 Yamamura/Research/check_power_band_singular_uniform.py --limit 1201 --max-m 9

Exact scope: all odd 3<=n<=1201 and all odd primes with e>=2, 2<=m<=9, plus e=1 controls at n<=101. PASS: 2593 pairs, 2318 power pairs, 284 ramified pairs, 243 singular pairs (89 identity-singular), 161 positive order checks and order-group bounds, 33 full modular resultant controls, 18 rough-square controls (17 prime-square power controls), 4800 divisor-weight identities, three harmonic prime controls. 9.49 s wall / 130184 KiB peak RSS. The executed script and committed Git blob SHA match: 15561462141e73082b70ba43d1c5e71edc0849f4. These finite controls are not the proof of the asymptotic estimate.

Lean/lake/elan absent from PATH; git ls-remote failed: "Could not resolve host: github.com". Fresh checkout, Lean, cache, repository unit tests and verifier NOT RUN. No formal/linked promotion. First formal obligation: integer multiplication determinant rank-deficit divisibility p^f | R_d, then root-order classification including p|n and exact CRT count; use #202 for the local bridge and quantitative PNT for section 3. Next commands from a fresh checkout:

    python3 Yamamura/Research/check_power_band_singular_uniform.py --limit 1201 --max-m 9
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The remaining mathematical goal is pointwise negative sign or odd valuation at some p for every hard square n; this PR does not prove or refute Yamamura's conjecture.
