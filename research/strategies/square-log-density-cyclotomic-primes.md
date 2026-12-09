# Logarithmic density one on square and fixed even-power degrees

Refs #1, #2, #13, #16, #19, #25. Role: mathematical research. Graph node target, exploration. Candidate proof; the exact algebraic resultant against `X+X²/2` is Lean verified, while its mod-p instantiation and the density proof are not.

## Exact claim

Fix integers h>=1 and c>=1 with c=1 mod 4. Put n=c t^(2h), t positive odd. Let E be the odd t for which disc(F_n) is a rational square, or more generally for which none of the second-leading-digit unit witnesses constructed below works. Then

    lim_(T -> infinity) (sum_{t<=T, t odd, t in E} 1/t)
                       / (sum_{t<=T, t odd} 1/t) = 0.

In particular c=h=1 settles logarithmic density one among odd square degrees, not just among all degrees. The claim also applies to every fixed even-power subfamily (not a consequence of the square case alone). Using the known alternating containment, the same holds for degrees with full symmetric Galois group. For any fixed positive integer K, the set with fewer than K of the constructed witnesses also has logarithmic density zero.

## 1. Exact second-band reduction, including ramification

Let p>3 prime, q=p^e with e>=1 and 2q<=n<3q. Write n=p^a d, p not dividing d. Put G_j=1+X+...+X^(j-1), A=q F_n, R=Res(G_n,A). Since n=1 mod 4, the rational discriminant is n q^(-(n-1)) R (Cullinan–Gajek-Leonard, Integers 25 (2025) A39, pp. 2–3, https://math.colgate.edu/~integers/z39/z39.pdf).

Over F_p, A=H_2^q with H_2=X+X^2/2, and G_n=(X-1)^(p^a-1)G_d^(p^a). These identities follow by coefficient reduction and Frobenius. By multiplicativity and Fermat, R mod p = Res(G_d,H_2): the extra H_2(1)=3/2 factor has exponent (p^a-1)q, divisible by p-1, and the remaining power p^(a+e) acts trivially in F_p. This includes a=0. Since d is odd, resultant symmetry and evaluation at roots of H_2 give

    R mod p = 2^(-(d-1)) G_d(-2)
            = 2^(-(d-1)) (1-(-2)^d)/3. The algebraic resultant identity behind the first equality is kernel-checked in `Yamamura.Research.QuadraticGeometricResultant`; coefficient reduction and finite-field instantiation remain unformalized.

The power of 2 is a square but is not generally 1. For p not dividing c, a=2h v_p(t) is even and d=c(t/p^v_p(t))^(2h). If the displayed residue is nonzero, the p-adic valuation of the discriminant is a-e(n-1), even, and its normalized unit has quadratic character

    chi_p(c (1-(-2)^d)/3).

A value -1 certifies nonsquareness. A value 0 gives no conclusion.

## 2. Construct infinitely many primes with independent exponent moduli

For every prime r=1 mod 4h with r not dividing c, choose an odd prime divisor p=p_r of N_r=(2^r+1)/3 such that p=3 mod 4. Such a prime exists because N_r=3 mod 4. Also 3 does not divide N_r: by LTE v_3(2^r+1)=1+v_3(r)=1 for r>=5 (alternatively reduce modulo 9). So p>3. The order of -2 modulo p divides r and is not 1, hence equals r. Consequently p=1 mod r, p_r is distinct for each r, p<=N_r<2^r. Discard the finitely many r with p_r dividing c.

For t nonzero mod r, write b=(-2)^(c t^(2h)) in F_p, where the exponent can be reduced mod r. Then b!=1, and chi_p(b)=1 because b has odd order. Since p=1 mod r, the exponent d in section 1 is congruent to c t^(2h) mod r even when p divides t. As 4h divides r-1, choose u in F_r^* with u^(2h)=-1, by cyclicity. Replacing t by ut sends b to b^(-1); and

    chi_p(c(1-b^(-1))/3)
      = chi_p(-b^(-1)) chi_p(c(1-b)/3)
      = -chi_p(c(1-b)/3).

Thus exactly (r-1)/2 of the r residue classes t mod r are nonsquare witnesses whenever the band 2p^e<=c t^(2h)<3p^e is active. t=0 mod r is singular and excluded. Denote the good residue set by C_r, beta_r=|C_r|/r=(r-1)/(2r).

## 3. Pairwise independence for logarithmically weighted odd integers

On odd integers t define I_r(t)=1 precisely when t mod r is in C_r and the band is active for some e>=1. The finite initial cutoff e>=1 does not affect a logarithmic limit for any fixed p.

Write v=log t. The band condition is equivalent, up to the finite initial cutoff, to the phase

    (log c + 2h v)/log p mod 1
             in [log 2/log p, log 3/log p).

Its relative length is lambda_p=log(3/2)/log p. For distinct p and p', the two frequencies 2h/log p, 2h/log p' have no nonzero integer relation, since that would imply equality of nontrivial integer powers of distinct primes. For a nonzero integer Fourier vector (m,k), the integral of the corresponding exponential over [0,L], divided by L, tends to zero by explicit integration. Trigonometric polynomial approximation, or Weyl's criterion with boundary sets of Haar measure zero, gives joint uniformity on the two-dimensional torus. Hence the limiting time average of a single band is lambda_p, and that of a pair is lambda_p lambda_p'.

Here is the discrete step, so no independence of discrete logs is assumed. For any fixed modulus M and periodic indicator f of mean rho, the sum of f(t)-rho on any integer interval is bounded by 2M. Partial summation yields

    sum_(A<=t<B) f(t)/t = rho int_A^B dx/x + O(M/A)

for real A>=1, with an absolute constant (the integral-vs-integer endpoint discrepancy is included). The active band, or the intersection of two active bands, is a union of disjoint intervals in t. Every left endpoint is either 1 or a left endpoint of one of the geometric progressions (2 p^e/c)^(1/(2h)); their reciprocals above 1 sum to a finite constant for fixed primes and h. Thus the total error for a single or paired band is O(1) as T grows, including truncation at T. Apply this to f indicating odd t with a good residue at r, or at both r and r'. The CRT gives respective means beta_r/2 and beta_r beta_r'/2, since r,r' are distinct odd primes. Divide by sum_{t<=T, odd}1/t=(log T)/2+O(1). Therefore

    E_log I_r -> alpha_r=beta_r lambda_p,
    E_log I_r I_r' -> alpha_r alpha_r'    (r != r').

Only pairwise irrationality is used. No conjectural joint rational independence of the reciprocal logarithms is needed.

## 4. Divergence and the density conclusion

For a finite set J of retained r let S_J=sum_{r in J} I_r and mu_J=sum alpha_r. The limiting first moment is mu_J and the limiting second moment is mu_J^2 + sum alpha_r(1-alpha_r). Cauchy–Schwarz applied to S_J 1_(S_J>0) gives

    limsup E_log[1_(S_J=0)] <= 1/(1+mu_J).

For K fixed with mu_J>K, Chebyshev similarly gives limsup E_log[1_(S_J<K)] <= mu_J/(mu_J-K)^2. These bounds also hold for the set lacking all the witnesses, or lacking K of them, respectively.

For r>=5, beta_r>=2/5 and log p_r<r log 2, hence

    alpha_r >= (2 log(3/2))/(5 r log 2).

The reciprocal primes in the progression r=1 mod 4h have divergent sum (standard consequence of the prime number theorem in fixed arithmetic progressions, or Dirichlet's theorem in its reciprocal-prime form). Removing finitely many primes leaves divergence. Exhaust the progression by finite J: mu_J tends to infinity, yielding both claims. No GRH or heuristic independence is used.

## 5. Limits, proof dependencies and next goals

This closes no universal target obligation: zero logarithmic density is compatible with infinitely many isolated exceptions, and even does not imply zero upper natural density. The second-band rule misses all t=0 mod r and inactive bands; the argument does not resolve singular cases. PRs #8–#9 and #23 already obstruct fixed finite local-prime sets, consistently with this result. In particular it would be incorrect to exchange the finite-J limit with the choice of a witness for every t. The new delta over #16/#19 is a density result specifically within square and fixed even-power subfamilies, whereas density one among all n does not constrain them.

A sharper next mathematical question is a uniform quantitative upper bound for gaps with no active prime or no nonresidue, possibly using growing sets of orders with effective discrepancy. Even that would require a separate argument to eliminate every exceptional degree. Independent global norm or ramified methods may be needed.

Formalization order: (i) exact mod-p second-band resultant identity including the square leading factor and p dividing t; (ii) cyclotomic prime existence and exact complement lemma over ZMod p; (iii) CRT weighted interval estimate; (iv) pairwise continuous equidistribution and second moment; (v) reciprocal-prime divergence for fixed progressions. The algebraic factor of (i) is now formalized; the remaining first goal is its mod-p coefficient reduction/instantiation, matching #2.

## 6. Reproduction

Run python3 Yamamura/Research/square_log_density.py with SymPy 1.14.0. Exact checks: 11 prime pairs, 13,460 complementary residue checks over the listed fixed c,h, 16 generic full-degree modular polynomial resultants (1 singular, 6 nonresidues), and 642 ramified exponent reductions. Python 3.13.5; 14.16 s, peak RSS 129228 KiB. An initial exact equality check omitted the square factor 2^(-(d-1)) and failed; including that factor gives the reported matches. These checks do not prove the analytic limit.

Lean 4.36.0, cache, standard unit tests and verifier NOT RUN: lean/lake/elan absent; git ls-remote fails DNS. On a Lean-enabled checkout, run lake exe cache get, python3 -m unittest discover -s tests, and python3 scripts/verify.py. Target, graph and route unchanged; this is an exploration draft.
