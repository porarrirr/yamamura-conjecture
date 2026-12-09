# All-depth weighted cyclotomic logarithm formula above the degree

Refs #1 (target/exploration; [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7545709876)), #62/#74/#253/#254/#270/#277/#301/#305/#307/#308/#310/#311/#312/#318/#322/#325–#328 and concurrent #329–#336. Primary role: mathematical research. Prose proof, exact modular checker, companion restricted-route obstruction; no formal promotion.

## Exact statement

Let n>1, p>n be prime (p odd), f>=1 with n | p^f-1, P=p^f, k=(P-1)/n, and O the integers of the unramified degree-f extension of Q_p. Write mu for Teichmuller roots of unity in O. For w in mu other than 1, define

    ell_p(w) = (1/p) log((1-w^p)/(1-w)^p) in O.

Reduction identifies mu with F_P^*, so 1-w and 1-w^p are units; the logarithm argument is in 1+pO. For each nonidentity z in mu_n and every 1<=h<=f,

    F_n(z) = 1 + sum_{w^k=z} (1-w) ell_p(w) mod p^h.       (1)

In particular the unweighted sum equals ell_p(z) exactly:

    sum_{w^k=z} ell_p(w) = ell_p(z).                         (2)

Thus the actual critical value is congruent to 1+ell_p(z)-sum_{w^k=z} w ell_p(w), not just a function of the relative unit norm. This extends #277's split first-digit p=2n+1 root equations to every above-degree prime, arbitrary residue degree, and arbitrary finite precision (choose f a sufficiently large multiple of ord_n(p)). It is different from the q-adic relative norm congruences at the degree prime in #311/#322. No conductor bounds or RH/GRH inputs.

### Proof of (1)

Set N=p^(f-1) and D=Y d/dY. The finite p-unit log is

    S(w)=sum_{1<=i<P, p∤i} w^i/i
        = sum_{a=1}^{p-1} w^a sum_{j=0}^{N-1} (w^p)^j/(a+pj).

All denominators are units. Modulo p^h expand each inverse by the finite geometric series sum_{t=0}^{h-1} (-p)^t j^t/a^(t+1). The inner power sums equal D^t[(1-Y^N)/(1-Y)] at Y=w^p. In the Leibniz expansion, each term differentiating Y^N at least once has a factor N; it occurs with t>=1 and is multiplied by p^t, so it vanishes modulo p^h since v_p(N)=f-1 and h<=f. Also (w^p)^N=w^P=w. Thus

    S(w) = (1-w) sum_{a=1}^{p-1} sum_{t=0}^{h-1}
        (-p)^t w^a/a^(t+1) [D^t(1/(1-Y))]_(Y=w^p) mod p^h.    (3)

To identify the rational expression with ell_p, work first over Z_p[X,(1-X)^(-1),(1-X^p)^(-1)], p-adically completed. The polynomial ratio (1-X^p)/(1-X)^p differs from 1 by an element of p times this ring. The series log(1+T)/p converges since its j-th term is divisible by p^(j-1-v_p(j)). Its formal power series in X, coefficientwise, is

    (log(1-X^p)-p log(1-X))/p = sum_{i>=1,p∤i} X^i/i.

Grouping i=a+pj and expanding 1/(a+pj) modulo p^h identifies it with the double sum in (3) (without 1-w), as a formal series. This identity holds in the rational localization modulo p^h: both sides are finite rational expressions modulo p^h, and clearing denominators with constant term 1 shows the formal-series map is injective there. Evaluation at w is valid because both denominators are units. This proves S(w)=(1-w)ell_p(w) modulo p^h, without evaluating an infinite ordinary power series at |w|=1.

Finally every fiber w^k=z has k Teichmuller points and no point 1. For an exponent i, its sum of w^i is zero unless k|i, when it is k z^(i/k). Since p∤k and n<p, every exponent i=kj for 1<=j<=n is a p-unit. Interchanging finite sums gives the exact equality sum_{w^k=z} S(w)=sum_{j=1}^n z^j/j. Combining (3) proves (1).

### Proof of (2)

The polynomials T^k-z and T^k-z^p give product_{w^k=z}(1-w)=1-z and product_{w^k=z}(1-w^p)=1-z^p: raising w to p bijects the first fiber onto the second. The logarithm is additive on 1+pO. Taking the product of the ratios in ell_p proves (2).

## Application to the actual norm valuation matrix

For L=lcm(1,...,n), A=L F_n and d>1 dividing n, p>n implies L is a unit and all primitive d-th roots are unramified. Hence v_p(R_d)=sum_z v_p(F_n(z)), over primitive d-th roots z. For every h>=1 choose f>=h divisible by ord_n(p). Define C_(p,d,h) to count primitive d-th roots z for which 1+sum_{w^k=z}(1-w)ell_p(w) vanishes mod p^h. Theorem (1) gives exactly

    v_p(R_d) = sum_{h>=1} C_(p,d,h).

The sum is finite because the actual norms are nonzero. The count is independent of the chosen sufficiently large f. In particular the full above-degree valuation-matrix row has odd sum precisely if the sum over all d and h of these counts is odd. For n=q^2, this tests both lower and upper factors using the same unramified logarithm map, including above-degree split and nonsplit primes and repeated valuations. For general composite squares it does not need a conductor-by-conductor choice of field. It is a root-level reformulation using actual harmonic evaluations, not an upper bound on common support or a selector for p; the field and fiber sizes may be enormous.

## Two exact fixed-target obstructions

For any odd p and nonidentity Teichmuller unit z,

    (1-z^(-p))/(1-z^(-1))^p = (1-z^p)/(1-z)^p,

so ell_p(z^(-1))=ell_p(z) exactly, not merely at finite precision. By (2) the unweighted fiber sums at z and z^(-1) agree to every depth as well. Nevertheless for the actual fixed F_25, p=751 (prime, 751=1 mod 25), the primitive fifth roots 80 and 460 mod 751 are inverse and have actual critical valuations 1 and 0. Thus the unweighted logarithm alone, even at infinite precision, cannot distinguish their singularity; discarding the weights loses actual information at fully split above-degree primes. The p=751 root is a replay of the lower norm factor in #305, not a claim of a new solved degree or an actual common collision.

A second distinction is necessary in applying #307/#327's forced repeated rational prime valuation: at n=25, p=31>n, the primitive fifth roots 2,4,8,16 have valuations 1,1,0,0 respectively. Thus v_31(R_5)=2 even though no individual primitive fifth root has valuation >=2. The prime 31 is nonlifting (31^4=21 mod 25), so v_31(R_25)=0 by the established support filter #253/#305/#307. This is an actual fixed-constant-1 instance of a private repeated *norm* valuation generated by two distinct simple valuation-one roots. The q=5 integer factorization is known from #305; the point here is the exact rootwise obstruction. In particular, proving every critical root has p-adic valuation at most one would not imply that R_q is squarefree outside the lift primes, even when the residue degree is one. This does not contradict the correct formulation of #307 or prove anything about the global square hypothesis.

## Verification and handoff

Exact standalone Python 3 modular quotient-ring checker (no floating point): 64 nonidentity root distribution tests at (p,f,n,h)=(101,1,25,1),(751,1,25,1),(17,2,9,2),(13,3,9,3), including nontrivial nonsplit residue degrees, and corresponding unweighted and inversion checks. Eight exact actual fifth-root valuations at p=31,751. The checker uses irreducible X^2-3 over F_17 and X^3-2 over F_13, computes Teichmuller lifts mod p^(h+1), and truncates log/p at 2h+1 terms; remaining j satisfy j-1-v_p(j)>=h. Local replay PASS.

Lean 4.36.0 now contains `Yamamura.Research.WeightedCyclotomicLog`: kernel-reduced exact divisibility controls for the four distribution rows, distribution-test count, inverse-root congruences, inverse-obstruction row shapes, repeated norm valuation count, and support-filter congruences. The finite root filter in unramified rings, finite geometric/Euler derivative identity, localized rational logarithm identification, valuation count bridge, and actual harmonic evaluations remain unformalized. Local verification: PASS exact standalone Python modular quotient-ring checker (64 nonidentity root distribution tests, 8 exact actual fifth-root valuations); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: finite root filter in unramified rings and the finite geometric/Euler derivative identity (3), then the localized rational log identification and the valuation count bridge. Next commands:

    python3 Yamamura/Research/check_weighted_cyclotomic_log.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The mathematical goal remains a pointwise constraint on the actual *weighted* log sums, strong enough to exclude simultaneous odd support at huge/shallow lift primes or to produce a private odd valuation or a nonsquare unit; in particular the D=1 case and arbitrary composite column sum remain unresolved. #331/#332/#334 rule out growing small-prime cutoffs; #335/#336 address shifts, not the fixed constant. #329's formal tower and #330/#333's additional towers do not settle the target. No new global degree coverage or proof obligation of the fixed target discharged; the eliminated auxiliary inferences are specified above. Target/Result/proof graph/route/STATUS/verifier unchanged.

## Lean weighted log input

`Yamamura.Research.WeightedLogInput` kernel-checks the weighted logarithm inputs: constant-weight extraction from finite sums, additive splitting of weighted sums, reflection reindexing of range sums (the inversion-pair reindexing), and inverse-pair weight constancy `j + (N−j) = N`. The existing `WeightedCyclotomicLog` exact certificates compile and verify. Registered as graph node `weighted-log-input`. The all-depth weighted congruence assembly, nonsplit residue degree extension, and trace identity remain unformalized.
