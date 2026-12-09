# Relative Kummer conductor improves the square-degree witness sieve

Refs #1 (target/exploration), #49, #78, #151, #173, #194. Primary role: mathematical research. This is an unconditional analytic proof candidate, not a Lean-verified theorem. No target, route, graph or STATUS change. Compared with #194 the new step is a global upper bound for completely split primes in a smaller Kummer field, using its *relative abelian conductor*, and selection in the progression 1 mod r rather than 1+r mod r².

## Claim

Write D_n=disc(F_n) and use natural logarithms. There is an absolute c>0 such that

    #{odd s <= Y : D_(s²) is a rational square}
        << Y exp(-c sqrt(log Y)/loglog Y).

In fact this bounds odd roots lacking any nonsingular second-band witness. Uniformly for every real interval J of length H, 1<=H<=Y/20, contained in [Y,21Y/20], the number lacking such a witness is

    << H exp(-c log H/(sqrt(log Y) loglog Y)).

The implicit constants are absolute, for sufficiently large Y. The stronger statement with growing witness multiplicity is made precise in section 5. No GRH (including GRH for nonabelian Kummer fields), Artin primitive-root conjecture or other conjectural analytic input is assumed. This does not eliminate all individual exceptional degrees.

## 1. Second-band witness, including ramification

For odd s>1 set n=s², G_n=1+X+...+X^(n-1), and let p>3 be prime with q=p^e, e>=1, 2q<=n<3q. Because n=1 mod 4,

    q^(n-1) D_n/n = Res(G_n,q F_n).

The rational prefactor on the left is a square. The coefficients of qF_n are p-integral; only the k=q,2q terms survive reduction, giving (X+X²/2)^q in F_p[X]. The resultant is compatible with reduction since G_n is monic (use the multiplication norm), including when its roots are repeated. By multiplicativity and reciprocity its reduction is

    ((1/2)^(n-1) G_n(0) G_n(-2))^q
      = (1/2)^(n-1) (1+2^n)/3    in F_p.

Here q is a Frobenius power; the reciprocity sign is positive. Thus the Legendre symbol of 3(1+2^n) being -1 suffices, even when p divides s. A negative symbol also guarantees nonsingularity of the normalized resultant. A zero is never counted as a witness.

## 2. Uniform finite-field moment (as in #194, independently checked)

Let r,Q be distinct odd prime divisors of ord_p(2), each occurring exactly once, and b=ord_p(2)/(rQ). Fix a residue s0 modulo b. CRT idempotents give

    2^(s²)=u h^(x²) g^(t²),

where h,g have orders Q,r, x=s mod Q, t=s mod r, and u is fixed. Write chi for the quadratic character including zero, and let w_v be the fraction of residues t mod r whose square is v. Then sum w_v=1 and sum w_v²=(2r-1)/r². For c in u<h>, define

    A(c)=sum_v w_v chi(3(1+c g^v)).

When v!=w the linear factors have distinct nonzero roots. Expanding the coset indicator using multiplicative characters trivial on <h>, the Weil multiplicative-character bound gives

    |sum_(c in u<h>) chi((1+c g^v)(1+c g^w))| <= 2 sqrt(p)+1.

Indeed each twisted complete sum over F_p^* has at most three distinct finite roots (0 and the two nonzero roots); representing the twist and the quadratic character as powers of a primitive character shows the polynomial is not a perfect power of the relevant order. The trivial twist may require removing the term at zero. Diagonal terms are at most Q. It follows that

    E_c A(c)^2 <= (2r-1)/r² + (2 sqrt(p)+1)/Q.

Pullback by x->h^(x²) costs at most a factor 2 in this nonnegative second moment, and the zero probability is <=2/Q, since for fixed t the zero equation has at most two x. Cauchy-Schwarz therefore bounds the probability of a nonnegative sign (zero or +1), uniformly in s0, by

    rho(p,r,Q)=1/2 + sqrt(1/r+(sqrt(p)+1/2)/Q) + 1/Q.

In particular rho<=2/3 uniformly as r->infinity and Q>P^0.55, p<=P->infinity.

## 3. New relative-conductor split-prime bound

For an odd prime r let K_r=Q(zeta_r), L_r=K_r(2^(1/r)). Eisenstein at 2 gives degree r for Q(2^(1/r))/Q, and this field is not Galois (it is real but some conjugates of the radical are nonreal); hence it is not a subfield of the abelian K_r/Q. Over K_r the splitting field of X^r-2 has degree r: its automorphism group injects into the cyclic group of r-th roots of unity and is nontrivial. Thus L_r/Q is Galois of degree r(r-1), with abelian subgroup H_r=Gal(L_r/K_r) of order r.

Let Q_r be the largest absolute norm of the finite conductor of a character of H_r. All r-1 nontrivial characters have identical finite conductors: they are faithful, and taking a nonzero power preserves the kernel on each local unit subgroup. The conductor-discriminant formula consequently gives Q_r^(r-1)=N_{K_r/Q}(disc(L_r/K_r)). The relative field discriminant divides the polynomial discriminant ideal of X^r-2 over K_r. Since the latter is generated up to sign by r^r 2^(r-1),

    log D_(K_r)=(r-2) log r <= r log r,
    log Q_r <= r log r+(r-1)log 2 <= 2r log r.

Use Thorner-Zaman, *A Chebotarev variant of the Brun-Titchmarsh theorem and bounds for the Lang-Trotter conjectures*, IMRN 2018, DOI 10.1093/imrn/rnx031, Theorem 1.1, equation (1.10) in arXiv:1606.09238v2, https://arxiv.org/pdf/1606.09238 (printed page 3). With base F=Q, conjugacy class C={1}, abelian subgroup H_r, fixed field K_r and conductor Q_r, their unconditional upper bound is

    pi_split(P,L_r/Q) << Li(P)/(r(r-1)),

when P is at least an absolute constant times

    D_K^246 Q_r^185 + D_K^82 Q_r^130 [K_r:Q]^(246[K_r:Q]).

Our conductor bounds show log of this threshold is at most 616 r log r + O(1) (the two exponents are bounded by 616 and 588 times r log r respectively). We use an upper bound for all primes up to P; no short-interval Chebotarev asymptotic or exclusion of exceptional zeros is needed.

For an unramified p=1 mod r with v_r(p-1)=1, r not dividing ord_p(2) is equivalent to 2^((p-1)/r)=1 mod p, equivalently X^r-2 has a root in F_p. All r roots then lie in F_p, since p=1 mod r. This is exactly complete splitting in L_r. The v_r(p-1)=1 condition is essential for the first equivalence.

## 4. Prime selection at the improved scale

Put L=log Y, K=floor(sqrt(L)/(1000 log L)), e=4K, P=(Y²/2)^(1/e), I=[(37/50)^(1/e)P,P], Delta=1-(37/50)^(1/e). Consider large Y so K>=1 and K->infinity. Each p in I obeys 2p^e<=s²<3p^e for every s in [Y,21Y/20], since .37Y²<=p^e<=.5Y² and (21/20)^2=1.1025<1.11. Delta is asymptotic to a positive absolute constant divided by K.

Choose any K distinct primes r_i in [100 K log K,200 K log K], which exist by the PNT for large K. Then log P >= L/(3K), r_i log r_i <= 200 K (log L)^2 and hence

    log P/(r_i log r_i) >= L/(600 K² (log L)^2) >= 10^6/600 > 616.

The threshold of section 3 holds uniformly with margin. Also K,r_i,Delta^-1 are bounded by fixed powers of log P.

Fix r=r_i and set B=Delta P/((r-1)log P). Siegel-Walfisz, with arbitrarily large fixed log-power saving at both endpoints, gives (1+o(1))B primes in I congruent to 1 mod r, uniformly in r. Brun-Titchmarsh removes the p=1 mod r² primes at cost O(B/r), so the sum of log(p-1) over the exact-r primes is (1+o(1))B log P.

We reproduce the large-factor step with the smaller modulus. For prime powers l^j<=P^0.49, l!=r, apply Bombieri-Vinogradov to the distinct moduli r*l^j<=P^0.495 (for large P), at both endpoints. The main term for the weighted sum of log l is at most (0.49+o(1))B log P by sum_(l^j<=z) log l/phi(l^j)=log z+O(1); weighted total error is O_A(P log^(-A) P) for arbitrary fixed A, hence o(B log P). We may upper-bound the exact-r subset by the full AP. The r term of the exact-r subset is O(B log r)=o(B log P).

Prime powers l^j>P^0.49, j>=2, contribute O(P^0.755 polylog P): for l<=P^0.245 use the geometric tail P/l^j<=P^0.51 summed over these l; for larger l use P sum_(l>P^0.245) 1/l². The +1 in each multiples bound contributes O(sqrt(P) polylog P). This is o(B log P). For primes P^0.49<l<=P^0.55 the interval Brun-Titchmarsh bound with modulus rl gives contribution at most

    (2 log(0.51/0.45)+o(1)) B log P

by the PNT and partial summation; log(Delta P/(rl))=(1-log l/log P+o(1))log P uniformly. Since 1-0.49-2log(0.51/0.45)>0.25, at least (0.25-o(1))B primes in the exact-r subset have a prime factor Q>P^0.55 of p-1. It is unique and occurs once. If Q does not divide ord_p(2), that order is <P^0.45; the union of prime divisors of 2^d-1 for d<P^0.45 contains O(P^0.9) primes, which is o(B).

Now remove missing r's using section 3, at cost at most

    O(P/(r(r-1)log P))=O(B/(Delta r))=o(B),

because Delta is of order 1/K and r>=100K log K. This is why we take the single AP 1 mod r and subsequently remove r²: using an AP modulo r² and this global split-prime bound would not give the required saving.

Finally, for each j!=i remove p=1 mod r_j. The two AP conditions are one class modulo rr_j, and Brun-Titchmarsh costs (2+o(1))B/(r_j-1); their union costs o(B). At least 0.1B choices remain for each i. Greedily choose p_i with distinct Q_i; each previously chosen Q excludes at most P^0.45+1 integers, hence the total extra cost is o(B). The p_i are automatically distinct (each excludes the other r_j). The Q_i cannot divide any other p_j-1 because both Q_i and Q_j exceed P^0.55. Nor can they equal any r_j. Thus all 2K private primes are distinct, occur to the first power in their own orders and do not divide the other orders.

## 5. Counting in full and short windows

For any 1<=k<=K use the first k selected primes. Write ord_(p_i)(2)=r_i Q_i b_i, M0=lcm(2,b_1,...,b_k), M=lcm(2,ord_(p_1)(2),...,ord_(p_k)(2)). Then M=M0 product_(i<=k) r_i Q_i and M<=2P^k. Conditional on any fixed odd residue modulo M0, all private pairs are uniform and independent by CRT, and each has negative sign with probability at least 1/3 by section 2. Thus the fraction with no negative sign is <=(2/3)^k. More generally the number of negative signs stochastically dominates Binomial(k,1/3), so the fraction with fewer than k/6 witnesses is <=exp(-k/24) (Chernoff). This counts true witnesses by section 1, even p_i|s, so there is no need to subtract roots divisible by the selected primes.

For a subinterval J of [Y,21Y/20] of length H with 1<=H<=Y/20 take

    k=min(K, floor(log H/(2 log P))).

When k=0 use the trivial bound. Otherwise M<=2sqrt(H). Each surviving residue mod M occurs at most H/M+1 times, so the number of odd roots with fewer than k/6 negative signs is at most (H+M) exp(-k/24) <=3H exp(-k/24). The same bound holds for lack of any witness when k>=1. Since 2log P=(L-(log 2)/2)/K, we have k>=K log H/L-1. Also K>=sqrt(L)/(2000 log L) for large Y. This proves the uniform short-window estimate and growing multiplicity whenever log H/(sqrt(L)log L) tends to infinity, for example H=exp((log Y)^a) for fixed 1/2<a<1. For fixed-ratio intervals H=Y/20, k=K-O(1). Summing such geometric blocks, those below sqrt(Y) are negligible and the others have comparable log Y, yielding the global bound in the claim.

This is a strict improvement over the fixed exponent a<1/10 in #194 (indeed the new exponent dominates (log Y)^a for every fixed a<1/2), with quantitative multiplicity also on subpower windows. It complements #173, whose much shorter windows and general polynomials are a different scope.

## 6. Exact finite checks and formalization handoff

Replay:
    python3 Yamamura/Research/check_relative_kummer_square_sieve.py

Python 3/SymPy: 615 direct root-count Kummer splitting controls for r<=43,p<=4000, including 99 split cases; finite simultaneous selection of four private pairs in the exact interval at P=2,000,000,e=16; five complete coset tables with 4,971,895 square-residue pairs, diagonal/fiber/zero inequalities checked with integers and each observed failure fraction <=2/3; conditional CRT control p=61,239, period 7140, common modulus 4. The finite r values 23,29,31,37 deliberately do not satisfy the asymptotic auxiliary-prime size range; the finite controls test the exact algebra/selection conditions, not the analytic uniformity. Separate 26 direct modular resultant controls, including the ramified case s=55,p=11, check section 1. No sampling of the finite tables. These computations are not a numerical verification of the PNT, Chebotarev, conductor-discriminant theorem or asymptotic error terms.

Lean 4.36.0, cache, repository unit tests and scripts/verify.py NOT RUN: no Lean/Lake/Elan in the execution environment and checkout DNS failure. This draft contains mathematical arguments and a reproducible arithmetic script; no formal declarations claimed. The unramified normalized second-band resultant evaluation is kernel-checked in `Yamamura.Research.OddSquareBandM2`. First remaining formal goal: extend the normalized second-band resultant identity to the ramified case p|s, then the order/splitting equivalence and relative conductor bound using equality of faithful cyclic characters' local conductors. The analytic prime-distribution inputs, Weil bound, CRT moment and final counting require separate formalization. Next commands from a pinned checkout:

    lake exe cache get
    python3 Yamamura/Research/check_relative_kummer_square_sieve.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The obstruction to complete resolution is now still pointwise: even this smaller upper bound permits infinitely many isolated exceptional square degrees. A different argument to rule out an individual remaining degree, or a deterministic witness-selection theorem, is necessary. No proof-graph state is promoted on the strength of this candidate.
