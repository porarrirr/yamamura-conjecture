# Concentration of simultaneous second-band witnesses on affine power parameters

Refs #1 (target/exploration), #151/#202/#227/#228/#230/#255/#256. Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542560081. Primary role: mathematical research. Prose proof candidate, not kernel checked. Reviewed specified PRs and concurrent metadata through #274. In particular #263 independently proves the fixed higher-power multiplier exceptional-set bound; credit that overlap. #269 concerns joint signs at one common prime across different degrees. Neither is claimed here as new. The distinct delta is a centered high-order additive large-sieve concentration theorem, used to obtain a positive fraction of **all** eligible primes in every one of a growing range of leading exponents, with the same square-root exceptional bound, also uniformly in affine parameters and growing powers.

## 1. Theorem

For sufficiently large real Y let L=log Y, S=sqrt(L log L), e0=ceil(sqrt(L/log L)). Let A,B,C be integers with A B != 0, and let h be any integer with 1<=h<=e0/1000. Let J be an interval of H>=1 consecutive integers j satisfying

    Y <= |A| |B j+C|^h <= 21Y/20.

For each j with A(Bj+C) odd set n_j=A^2(Bj+C)^(2h). For every integer e0<=e<=2e0 define

    P_e=(Y^2/2)^(1/e), alpha_e=(37/50)^(1/e),
    I_e=(alpha_e P_e, P_e].

There exist absolute c>0 and C0>0 such that, apart from at most

    O(sqrt(H) exp(C0 S))

parameters j, **for every e simultaneously** at least c P_e/(e log P_e) distinct primes p in I_e satisfy

    chi_p(3(1+2^n_j))=-1.

Each is a genuine second-band discriminant witness, even if p|n_j. More precisely, the witness fraction among the dense eligible common-cofactor bins defined below is 1/2+O(L^(-1/10)) in each bin simultaneously. The constants are uniform in A,B,C,h,J,e. These conclusions apply upon restricting to any odd hard-quarter degrees (and in particular to a block lying wholly in the hard quarter). For each n_j the prime sets at different e are disjoint since the second-band exponent is unique.

This is not a claim that the exceptional set is empty. It strengthens #228/#263 from absence-of-witness counting to concentration on many variable primes for each retained parameter; h=1,A=B=1,C=0 already gives the new multiplicity conclusion for general square roots. For fixed h>=2 the fixed-multiplier singleton count overlaps #263. Arbitrary affine step B and the growing h range are additional uniformities, with the bound here measured in log Y (the degree height).

## 2. Actual discriminant bridge and local averaging

Write Q_n=F_n'=1+X+...+X^(n-1). For any odd square n and p>3 with 2p^e<=n<3p^e, q=p^e, the polynomial qF_n is p-integral and reduces to (X+X^2/2)^q. Monic multiplication norms give

    Res(Q_n,qF_n) = 2^(-(n-1))(1+2^n)/3 mod p.

Since n=1 mod 8,

    disc(F_n)=n q^(-(n-1)) Res(Q_n,qF_n).

The external factors are squares, even when p|n. Thus a negative character in the statement is sufficient; zeros are counted as non-witnesses. This is the #151/#228 bridge and does not assume separability of Q_n modulo p.

Fix p with a prime Q>P_e^0.55 dividing ord_p(2) exactly once, b=ord_p(2)/Q, write 2=g v with g of order b, v of order Q. For any u in F_p^*, v' of order Q, d=2h, let

    f(t)=chi_p(3(1+u(v')^t)), t in F_Q.

For R<Q with R^d<p put M(t)=R^(-1) sum_{a=1}^R f(a^d t). The substitutions x -> a x permute F_Q, so mean_x f(x^d)=mean_x M(x^d). At most d preimages per t and Cauchy-Schwarz bound the square of this mean by (d/Q) sum_t M(t)^2.

For a!=a' the two polynomials 1+u X^(a^d), 1+u X^((a')^d) have unequal degrees, all roots nonzero, and are separable because the degrees are less than p. Their product has a simple nonzero root (from the larger polynomial). Expand the indicator of <v'> as the average of multiplicative characters trivial on it. Each twist of the quadratic character of the product still has nontrivial exponent (p-1)/2 at that root in a primitive-character representation; its twist at 0 cannot cancel this. Weil's multiplicative character estimate, exactly as in #228/#263, therefore gives

    |sum_t f(a^d t) f((a')^d t)| <= B_R=(2R^d+1)sqrt(p)+1.

Expansion of the square yields

    |mean_x f(x^d)| <= sqrt(d/R+d B_R/Q).

At most d values of x give zero. For R=ceil(L^2), h<=e0/1000, we have d log R<0.01 log p for large Y, since log P_e=(1+o(1))S to (2+o(1))S, p in I_e, and d log R<=(0.004+o(1))S. Also R<Q and d/Q negligible. Therefore the negative fraction is

    delta = 1/2 + O(L^(-3/4)),

uniformly in u,v',d and eligible p. Indeed d/R=O(L^(-3/2)) and d B_R/Q is exponentially small. This uses the higher-power pullback of #263, with R growing and explicit uniformity in d.

## 3. Prime selection, many dense bins

For all p in I_e and every j in J, 2p^e<=Y^2<=n_j<3p^e because 3p^e>1.11Y^2 while n_j<=1.1025Y^2. Let P=P_e and V=|I_e|/log P, so V is comparable to P/(e log P). Use the large-order-prime selection proved in #228 section 3, uniformly here since e is a fixed-power polylogarithm of P. For clarity the estimate uses PNT with arbitrary fixed logarithmic savings on the endpoints, BV up to P^0.49 on prime powers dividing p-1 (contribution <=(0.49+o(1))V log P), the elementary O(P^0.755 log P) bound for high prime powers of exponent at least two, and Brun-Titchmarsh on I_e for primes in (P^0.49,P^0.55] (contribution <=(2 log(0.51/0.45)+o(1))V log P). Their sum is <0.75 V log P, whereas sum log(p-1)=(1+o(1))V log P. Hence a positive proportion of primes have a unique prime divisor Q>P^0.55 of p-1. If Q is absent from ord_p(2), p divides the product of 2^r-1 for r<=P^0.45, which has O(P^0.9) distinct prime factors, negligible versus V. All these estimates are uniform over e0<=e<=2e0.

If H>=2, two consecutive j values imply |B|<=2(21Y/20) and |A|<=21Y/20, since |Bj+C|>=1. Thus log|AB|=O(L). Discard Q|AB: there are O(L/log P)=O(e0) such Q, and each has <=P^0.45 associated p=tQ+1. The loss is negligible. H=1 is trivial for the exceptional bound. At least c1 V primes remain, for an absolute c1>0.

For t=(p-1)/Q<=P^0.45 put W=P/t and let M_t count this bin. All its Q are distinct and >P^0.55, b|t and Q coprime to 2t. Unlike selecting just one bin, retain **all dense bins**, those with

    M_t >= c2 W/(e(log P)^2),

where c2>0 is a sufficiently small absolute constant. The discarded bins have total count <= c2 P/(e(log P)^2) sum_{t<=P^0.45}1/t, less than c1 V/2 by choosing c2 small. The dense bins contain >=c1 V/2 primes. In each dense bin M_t>=W exp(-O(log L)) and W>=P^0.55.

Fix a residue r modulo 2t, write j=r+2t z. The complementary exponent g^(A^2(Bj+C)^d) is constant u, since b|t. The map z -> Bj+C mod Q is bijective (Q does not divide B or 2t). Replacing v with v'=v^(A^2) preserves order Q. The negative residues of z modulo Q consequently have fraction delta_Q=1/2+O(L^(-3/4)) by section 2. This describes simultaneously the same integers z at every prime in this bin.

## 4. Centered elementary-symmetric large sieve (new general lemma)

Let distinct prime moduli Q_1,...,Q_M<=W have arbitrary subsets S_i of negative residues, with densities delta_i=|S_i|/Q_i. Define g_i(z)=1_{z mod Q_i in S_i}-delta_i, a real mean-zero function of period Q_i with |g_i|<=1. For integer k with 1<=k<=M and W^k<=D, put

    T_k(z)=sum_{I subset {1,...,M}, |I|=k} prod_{i in I} g_i(z).

For every fixed z, let mu=M^(-1) sum_i g_i(z). The average T_k(z)/binom(M,k) is the expectation of a product of k samples without replacement; mu^k is the corresponding expectation with replacement. Conditioning on distinct indices and the union bound for an index collision give

    |T_k(z)/binom(M,k)-mu^k| <= k(k-1)/M.

Both conditional products have absolute value <=1. Hence if k(k-1)/M<=tau^k/2, every z with |mu|>=tau satisfies

    |T_k(z)| >= (tau^k/2) binom(M,k).

Now expand each g_i in its finite additive Fourier series. Its constant coefficient is zero and its coefficient-square sum is its mean square, <=1 by Parseval. For a subset I, CRT shows all frequencies in the product have **exact reduced denominator** prod_{i in I}Q_i, because every individual frequency is nonzero modulo its prime. Different I have distinct denominators and hence disjoint frequencies. The Fourier coefficient-square sum of T_k is therefore <=binom(M,k). Since denominators are <=D, distinct frequencies have separation at least 1/D^2 modulo one. The classical additive large-sieve inequality gives, over any interval of at most N consecutive z,

    sum_z |T_k(z)|^2 <= (N+D^2) binom(M,k).

Combining these yields the exact general concentration bound

    #{z: |sum_i(1_{S_i}(z)-delta_i)| >= tau M}
        <= 4(N+D^2) tau^(-2k) / binom(M,k).                 (*)

No independence of z modulo the different primes is assumed. Only disjoint Fourier denominator supports and the classical additive large sieve are used. This is stronger in purpose than the arithmetic forbidden-residue sieve: it allows a positive fraction of local successes or failures at each exceptional point, and controls both tails. The sampling comparison is purely finite; no asymptotic hypothesis enters (*) other than its explicit k,M,tau condition.

## 5. Application and simultaneous concentration

Use a dense bin, M=M_t, and a fixed class r. Take N=ceil(H/(2t))+1, D=floor(sqrt N), k=floor(log D/log W), tau=L^(-1/10). If H<8tW^2 then log H=O(S) and the trivial bound H is already sqrt(H) exp(O(S)). Otherwise N is comparable to H/t and k>=1. Because H<=2.1Y+1 (the affine arguments are bounded by 21Y/20), log D<=L/2+O(1). Since log W>=0.55 log P>=(0.55-o(1))S, we have k<=e0 for all sufficiently large Y. Moreover log M>=(0.55-o(1))S, so k(k-1)/M <= exp(-(0.55-o(1))S) <= tau^k/2, as tau^k>=exp(-(0.1+o(1))S). In particular M>=k. All hypotheses of (*) hold. The bound

    log binom(M,k) >= k log(M/k)
        >= log D-log W-O(k log L)

uses M>=W exp(-O(log L)). The extra log(tau^(-2k))=(k/5)log L=O(S). Thus (*) is O(sqrt(N) exp(O(S))). Sum over <=2t residue classes, with t<=P^0.45=exp(O(S)); the result is O(sqrt(H) exp(O(S))) for the bin, uniformly. Outside this exceptional set the number of negative primes in the bin is

    sum_i delta_i + O(tau M) = M(1/2+O(L^(-1/10))).

Union over all dense bins (<=P^0.45) and every e in [e0,2e0] multiplies the bound by at most exp(O(S)), which is absorbed in C0. Dense bins contain >=c1 V/2 primes for each e, so for every retained parameter there are >=c P_e/(e log P_e) negative primes at every e, as claimed. The discriminant bridge establishes actual Q_p nonsquareness at each. In particular an all-exception affine progression cannot have more than exp(O(S)) consecutive eligible parameters within a common block with at least half odd parameters. This does not exclude a single exceptional degree.

## 6. Limits, verification and handoff

Analytic inputs: classical Weil multiplicative-character bound, PNT with logarithmic savings, BV, BT and the additive large sieve; references as in #228 (Kedlaya's analytic number theory notes, chapters on Bombieri-Vinogradov and the large sieve; standard Weil bound). No GRH is used. #258's vendored GRH does not resolve the pointwise second-band selection, and #273/#274's concurrent conditional conductor bounds do not assert that the actual auxiliary conductor always satisfies the needed size bound. The new centered sieve controls many genuine simultaneous witnesses rather than just a finite range or an auxiliary character at inadmissible primes. Still its exceptional bound is positive; the unresolved obligation remains to exclude every isolated survivor, or prove another global odd valuation. No claim that #256's actual local-square counterexample is eliminated.

Python 3.13.5 local exact checker: 30 prime/order pairs, 720 moments, 266 zeros, 61884 CRT checks, 6 finite arithmetic-sieve controls, 32 symmetric-sampling controls, 6 orthogonal CRT products; 1.35 s / 96832 KiB. This checks finite identities, not Weil or analytic prime-selection bounds. Lean 4.36.0 now contains `Yamamura.Research.AffinePowerWitnessConcentration`: kernel-reduced exact modular component certificates at representative prime/order pairs, centered-sampling dimensions, CRT support count, and replay dimensions. The sampling comparison, CRT Fourier support/Parseval argument, additive large sieve, Weil/prime-selection estimates, and #151 bridge remain unformalized. Local verification: PASS exact Python checker (30 prime/order pairs, 720 moments, 266 zeros, 61,884 CRT checks, 6 arithmetic-sieve controls, 32 symmetric-sampling controls, 6 orthogonal CRT products); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: sampling comparison for elementary symmetric sums, then CRT Fourier support and Parseval; import/formalize the additive large sieve and analytic inputs before linking to #151. Next commands:

    python3 Yamamura/Research/check_affine_power_parameter_sieve.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No changes to Target, Result, proof graph, active route, toolchain or verifier; no formal or linked status promotion. Draft only.
