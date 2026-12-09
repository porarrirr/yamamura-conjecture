# Uniform growing-band singular-prime counts via torsion packing

Role: mathematical research, target/exploration, #1. Extends #136 (fixed first-power bands) and complements #138 (pointwise exclusion of even-order singularities). #143 reports the kernel-checked reduction of the large-degree Galois problem to discriminant nonsquareness. Candidate mathematical proofs below, not Lean checked; no target, proof graph or route edits.

## 1. Statement

Write F_n=1+sum_{j=1}^n X^j/j, G_n=(X^n-1)/(X-1), H_m=sum_{j=1}^m X^j/j. Let n be odd, p an odd prime, Q=p^e the largest power of p not exceeding n, and m=floor(n/Q). Define a singular prime to be one with p not dividing n and Res(G_n,H_m)=0 mod p; the coefficients are p-integral because m<p. Let

I_(e,m)(n)=((n/(m+1))^(1/e),(n/m)^(1/e)].

**Theorem A.** Fix A>0. Uniformly for integers 2<=m<=(log n)^A and 1<=e<=E(n), where E(n)=o(log log n), the number of singular primes in I_(e,m)(n) is

    <= (n^(1/e))^((A+1)/(A+2)+o(1)).

The o(1) is uniform in e,m for the given A,E. For all sufficiently large n, every prime in the interval has largest power p^e<=n and p>m. The number of primes in the interval is asymptotic, uniformly, to its length divided by log(n^(1/e)). Consequently the proportion of singular or ramified primes tends to zero, with a power saving in n^(1/e) (up to the o(1) exponent). This is also true for every fixed e, with any fixed A. For A=1, e=1 the count is n^(2/3+o(1)); for A=2 it is n^(3/4+o(1)). These estimates are not claimed optimal.

**Theorem B.** Fix e>=1 and k>=1. Let n have at most k distinct prime divisors. For integer M>=2 satisfying n>(2M+1)^(e+1), put X=(n/M)^(1/e), and let J=((n/(2M+1))^(1/e),X], the union of leading-digit bands M<=m<=2M. The total number of singular primes in J is

    <= n^o(1) (M^k + sqrt(X M^(k+1))).

In particular almost all primes in J are nonsingular if M<=n^(1/(e(k+1)+1)-epsilon), for fixed epsilon>0. For prime powers, e=1, this allows M up to n^(1/3-epsilon).

**Theorem C.** For the same block J, without any restriction on the number of prime divisors of n, write P=P^-(n) for its least prime divisor. The number of singular primes is

    <= 2 sum_{q prime, q|n} tau(q-1)(M+MX/q)
    <= n^o(1) (M+MX/P).

Thus almost all primes in J are nonsingular when M<=n^(1/(e+1)-epsilon) and M<=P n^(-epsilon). In particular for every odd prime square n=q^2, each fixed e>=1 and every M<=n^(1/(e+1)-epsilon), the same conclusion holds. At e=1 this is M up to q^(1-2epsilon), much larger than logarithmic bands.

All theorems count eligibility for a unit-squareclass test, not nonresidue witnesses. They do NOT prove discriminant nonsquareness.

## 2. Uniform finite-group packing lemma

Let d>1 be odd, f>=1 an integer, k=omega(d), and T(d,f)=#{x in (Z/dZ)^*: x^f=1}. Cyclicity of units modulo odd prime powers and CRT give

    T(d,f)=prod_{q^a||d} gcd(f,q^(a-1)(q-1)).

The new bound, valid without size assumptions, is

    T(d,f) <= f min(f^k, d tau(f)^k/k!).

Proof: put g_q=gcd(f,q-1) and t_q=(q-1)/g_q. Since q^a has q-primary and prime-to-q parts, the factor gcd(f,q^(a-1)(q-1)) equals gcd(f,q^(a-1))*g_q. Over distinct q the product of the first factors divides f. For any positive integer t, at most tau(f) of the t_q can equal t: q=1+g_q t, and g_q is a divisor of f, so each (g_q,t) determines at most one prime. Sort the k positive t_q increasingly. The i-th t_q is at least i/tau(f), so their product is >=k!/tau(f)^k. Also d>=prod q>=(prod g_q)(prod t_q) and each g_q<=f. The two inequalities yield the claim. No prime-distribution input is used.

For every fixed A>0,C>0, uniformly in f<=C(log d)^A, the lemma yields

    T(d,f)<=d^(theta+o(1)), theta=A/(A+1).

Indeed write L=log d, U=log log d. From d>=k! follows k=O(L/U). The elementary bound tau(f)<=C_delta f^delta for each delta>0 gives log tau(f)=o(U) uniformly in the indicated range, so k log tau(f)=o(L). If k<=L/((A+1)U), use the f^(k+1) bound. Otherwise log(k!)>=k log k-k >= L/(A+1)+o(L), and use the other bound. Both give log T<=theta L+o(L). For bounded f, the same bounds and error estimates are uniform.

We also use the elementary uniform estimate log tau(N)=O(log N/log log N): split the prime factors at sqrt(log N); small primes contribute at most sqrt(log N)*log(1+log N/log 2), and for larger primes the sum of their multiplicities is at most 2 log N/log log N, with log(a+1)<=a log 2.

## 3. Singular root order, norm height, and weighted divisibility

In a band, p^e F_n reduces to H_m(X)^(p^e) in F_p[X]: terms with indices not divisible by p^e vanish, and terms with index jp^e give coefficient 1/j. If p does not divide n, every common root alpha of G_n,H_m has exact order d>1 dividing n and finite-field degree f=ord_d(p)<=m-1. This holds for every e.

Put C_m=lcm(1,...,m), h_m=C_m H_m/X, B_m=h_m(1). The integer R_(m,d)=Res(Phi_d,h_m) is nonzero: the positive coefficients of h_m strictly decrease, so its complex roots all have modulus >1 (Enestrom-Kakeya, or multiply by 1-X and apply the triangle inequality, with equality on the unit circle requiring X=1). Moreover |R_(m,d)|<=B_m^phi(d) by the complex root product. C_m<=m!, so log B_m=O(m log m); one can instead use C_m<=4^m as in #138.

If an order-d root of finite-field degree f occurs at p then

    v_p(R_(m,d)) >= f.

Indeed R_(m,d) is the determinant of multiplication by h_m on the free Z-module Z[X]/Phi_d. Reduction mod p has nullity deg gcd(Phi_d,h_m)>=f: the kernel consists of the multiples of Phi_d/gcd. Smith normal form (or integral row/column operations over Z_p) gives p^f dividing the determinant. Therefore, for any set of primes p>=L>1 with an order-d root of degree at least F, their number is bounded by phi(d) log B_m/(F log L). This weighted estimate is useful for polynomially growing m; just using p|R loses a factor F.

## 4. Proof of Theorem A, including arbitrary fixed e

Let X=n^(1/e), beta=(A+1)/(A+2)=1/(2-theta), D=X^beta. Since e<=o(log log n), log X=(log n)/e, m=X^o(1), tau(n)=X^o(1), and tau(q-1)=X^o(1) for every prime q dividing n (using the divisor bound in section 2). The lower endpoint of I is X/(m+1)^(1/e)=X^(1-o(1)), and n>(m+1)^(e+1) for all sufficiently large n. Thus p>m and p^(e+1)>n throughout the interval.

For an order d of a singular root there are three exhaustive cases.

* d<=D: use the norm height in section 3 with F=1. For each d the number of such p is <=d log B_m/log L <=X^(beta+o(1)). Sum over at most tau(n)=X^o(1) divisors.
* d>D, with some prime q|d satisfying q>X/D: ord_q(p)|ord_d(p)<=m-1. The number of classes mod q whose order is <=m-1 is <=m tau(q-1), since the group is cyclic and there are phi(r)<=r classes of exact order r|q-1. Each occurs at most 1+X/q<=1+D times among integers p<=X. Sum over q|n. This gives X^(beta+o(1)).
* d>D and every prime factor q of d is <=X/D: multiply its prime factors with multiplicity until the first partial product d_0 exceeds D. Then D<d_0<=X and d_0|d|n. Hence p^f=1 mod d_0 for f=ord_d(p)<=m-1. Because d_0>=X^beta, log log d_0=(1+o(1))log log n uniformly in the range under consideration. Applying section 2 with A+delta for arbitrary fixed delta>0 (and then letting delta tend to zero), the number of possible classes for each f is <=d_0^(theta+o(1)). Each class occurs at most 1+X/d_0<=2X/d_0 times. Summation over m-1 possible f and divisors d_0 of n gives at most
      X^o(1) * X D^(theta-1) = X^(beta+o(1)).
  Here the extracted divisor is critical: counting classes modulo the original d can be ineffective when e>1 and d>X.

Their union proves the bound. The excluded ramified primes number at most omega(n)=X^o(1). For prime counts use the classical de la Vallee Poussin PNT remainder pi(x)=li(x)+O(x exp(-c sqrt(log x)); see https://encyclopediaofmath.org/wiki/De_la_Vallee-Poussin_theorem . The interval length is X/e times the integral of t^(-1-1/e) from m to m+1, so it is at least X/[e(m+1)^(1+1/e)] = X divided by a polylogarithmic factor in n. The PNT error is negligible uniformly, because log X >= log n/E(n) and sqrt(log X) dominates log log n. Its main term is length/log X times (1+o(1)). Since beta<1, the singular proportion vanishes.

## 5. Proof of Theorem B

Fix d|n, d>1, and group possible f=ord_d(p)<=2M-1 into dyadic intervals F<=f<2F (F a power of two). For each m in [M,2M], the weighted height estimate of section 3 is O_e(d M/F): log B_m=O(M log M) and log L>=c_e log n by the hypothesis on M. Summing over <=M+1 digits bounds the count for this d,F by O_e(d M^2/F).

Alternatively f divides phi(d), so there are at most tau(phi(d))=n^o(1) possible f in the dyadic interval. Each f-torsion set has <=f^k elements by the CRT formula, since there are at most k cyclic factors. Each residue class occurs at most 1+X/d times in J. This gives n^o(1) F^k(1+X/d).

Use min(a d,b+c/d)<=b+sqrt(ac), with a=M^2/F, b=F^k, c=XF^k, absorbing constants and n^o(1) factors. (If d<=sqrt(c/a) use a d, otherwise use b+c/d.) This yields n^o(1)(F^k+sqrt(X M^2 F^(k-1))) <= n^o(1)(M^k+sqrt(X M^(k+1))). Summing over O(log M) dyadic intervals and tau(n) divisors proves B. For fixed e the interval J has length comparable to X, with constants depending only on e (ratio of endpoints between 2^(-1/e) and (5/2)^(-1/e)). PNT gives order X/log X primes. Under M<=n^(1/(e(k+1)+1)-epsilon), M^(k+1)/X has a fixed power saving, so both terms are negligible. Ramified primes again negligible.

## 6. Proof of Theorem C

Choose any prime q dividing the order d of a singular root. Then ord_q(p)<=2M-1. The number of eligible classes mod q is at most 2M tau(q-1); each has at most 1+X/q representatives in J. Union over q|n gives the exact displayed bound. Under the stated conditions both M/X and M/P have a power saving, so the PNT estimate proves the proportion claim. For n=q^2, P=q=sqrt(n); the condition on M implies both requirements, for any fixed e>=1.

## 7. Connection to the exact remaining obstruction

For n=1 mod4, Q^(n-1) disc(F_n)=n Res(G_n,QF_n), with square multiplier Q^(n-1). At p not dividing n outside the singular set this is a p-adic unit with quadratic character equal to that of n Res(G_n,H_m) mod p, since the reduction raises the resultant to the odd power Q. In particular Theorems A-C remove singularity as a serious *counting* obstruction over much larger bands than #136, including prime-power bands and rough degrees, but do not force any negative character. Neither an arbitrary number of nonsingular primes nor the density-one conclusion implies a nonsquare discriminant. The pointwise existence of a nonresidue unit or odd valuation, especially for each odd square n, remains open. For example, the monomial band m=1 has unit squareclass n, which is a square for square n, regardless of how many primes are available. No such inference is made here.

A possible next direction is a uniform character-correlation bound for the compressed resultants at a moving family of primes; the new upper bounds allow a character theorem with a power-saving exceptional set to discard singular primes without needing pointwise singularity exclusion. This is a mathematical obligation, not an established character estimate.

## 8. Exact finite audit and handoff

The companion dependency-free script was executed in hosted V8 using exactly its main function. It passed: 120000 torsion-packing comparisons (odd d<=3001, f<=80); 1800 independent brute-force CRT torsion counts; 9108 divisor extractions and 45868 large-prime branch controls; 2695 exact integer determinant valuation comparisons (odd d<=31, 2<=m<=9, odd primes<=101 with p>m and p not dividing d), including 48 positive gcd degrees; 19757 finite-field singularity tests (odd n<=901 plus prime squares q^2 with q<=43, odd p<=1200, p<=n/2, p not dividing n, 2<=m<=32, every maximal exponent), 419 singular pairs and 432 exact-order positive degree checks; 78 prime-square blocks. The gcd and Bareiss determinant implementations are independent. Finite checks are not proof of the asymptotic statements.

Replay: node Yamamura/Research/check_growing_band_torsion.js

Lean/lake/elan not installed in local container; git remote DNS failed. Lean/cache/tests/verifier NOT RUN. First formal goal: prove the finite packing inequality T(d,f)*k! <= f*d*tau(f)^k by CRT and the ordered t_i multiplicity argument (alongside T<=f^(k+1)); then the divisor extraction lemma, rank-deficiency determinant divisibility, and analytic bounds. First remaining mathematical goal for the target: pointwise nonsquare unit selection, not nonsingularity. Handoff commands: node Yamamura/Research/check_growing_band_torsion.js; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No claim of a formal declaration or proof-graph progress.
