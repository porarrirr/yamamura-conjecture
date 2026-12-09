# Superlogarithmic near-half prime gaps with prescribed local squares

Role: mathematical research, target/exploration, refs #1, #68, #4/#5. The target, proof graph and active route remain unchanged. This is a proof candidate for an obstruction, NOT a counterexample to Yamamura. Lean 4.36 and the repository harness were not run (lean/lake/elan absent).

## Claim

Write log_j for the j-fold natural logarithm. For any fixed finite set S of primes, there exist arbitrarily large odd square degrees n=s², with a constant c>0, such that:

1. disc(F_n) is a nonzero square in Q_p for every p in S and also for p=2.
2. Every odd prime p<n/2 has n-2p > c log n log_3(n)/log_4(n), whenever n is sufficiently large along the constructed sequence.

In particular a witness method combining any fixed prime set with near-half primes at offsets O(log n) cannot cover all odd square degrees. The claim does not exclude witnesses at other primes, or at larger offsets. It strengthens the primorial Omega(log n) gap of #68 even when combined with the fixed-prime obstruction of #5. No GRH or independence of logarithms is assumed.

## A. Quantitative CRT covering

Take a real x tending to infinity, z=floor((log x)/10), A=log(log x)/log(log(log x)), Y=floor(x A), all sufficiently large. Initially prescribe s=1 mod 2 and all odd primes q<=z; prescribe s=0 mod all primes z<q<=x. An offset k=3 mod 4, 3<=k<=Y, is covered if s²=k mod some prescribed odd prime. Such a prime divides (s²-k)/2; if that quotient exceeds q it is composite.

Uncovered k have no prime factors in (z,x] and are not 1 mod any odd prime <=z. Since Y<x², each is either z-smooth or k=a*l with l>x prime and a<=Y/x (all prime factors of a <=z).

Smooth count: by Rankin's bound at exponent 1/2,
  # {k<=Y: k is z-smooth} <= sqrt(Y) product_(q<=z) (1-q^(-1/2))^(-1)
  <= sqrt(Y) exp(O(sqrt(z))) = x^(1/2+o(1)).
The last estimate follows by bounding the sum of q^(-1/2) by the sum over integers.

For nonsmooth k fix a. Let P be the product of odd primes <=z. By the prime number theorem log P=(1+o(1))z, so P<=x^(1/5). For q|P with q not dividing a the reduced residues l=inv(a) mod q are forbidden; for q|a there is no restriction. The fraction of admissible reduced residues is
  f_a = product_(q|P, q not dividing a) (1-1/(q-1))
      <= C a/(phi(a) log z).
Indeed each factor is <=1-1/q, use Mertens' product and restore the omitted prime factors dividing a. Brun–Titchmarsh applied to each admissible residue at upper endpoint Y/a>=x gives at most
  C (Y/a) f_a/log x <= C Y/(phi(a) log x log z)
possible l. Summation gives at most
  C Y log(2A)/(log x log z) = O(x/log x)
nonsmooth uncovered offsets. Here sum_(a<=A) 1/phi(a)=O(log(2A)): expand a/phi(a)=sum_(d|a) mu(d)^2/phi(d) and bound the convergent Euler product sum_d mu(d)^2/(d phi(d)). Also log z ~ log log x and log A ~ log log log x. No sieve asymptotic for growing moduli is needed; the upper bound suffices.

Add s=0 mod l for each distinct large prime l appearing in a nonsmooth uncovered offset. The added primes exceed x, are <=Y, and cost O(x) in the log modulus.

For each remaining smooth offset k (there are x^(1/2+o(1))), choose an unused prime q>Y with q=1 mod 4k, of size x^O(1). Here are explicit existence and distinctness details. By the prime number theorem there are >>Y/log Y primes r in (Y,2Y]. For a fixed absolute Linnik exponent L, choose r not dividing q'-1 for any previously assigned smooth-patch prime q'. Each previous q' is <= C(8Y²)^L and hence its q'-1 has O_L(1) prime factors in (Y,2Y]. The number forbidden is x^(1/2+o(1)) = o(Y/log Y). Apply Linnik to the reduced class 1 mod 4kr to obtain q<=C(4kr)^L. Then q>Y, distinct from all previous patches and all initial/large-factor primes. Quadratic reciprocity implies (k/q)=1 since q=1 mod 4k, so choose s equal to a square root of k modulo q. The log-modulus cost for all these patches is x^(1/2+o(1)) O(log x)=o(x). This argument avoids assuming uniform distribution in progressions beyond the cited Linnik bound.

All congruences are consistent by CRT, since each prime is assigned once. Their modulus M satisfies log M=Theta(x): the initial primes already have log product ~(x), and additions cost O(x). Every k=3 mod 4 in [3,Y] has a prescribed divisor q of (s²-k)/2, with q<=x^O(1).

## B. Simultaneous fixed local squares without sacrificing the bound

Set P0=S union {2}. Define a one-parameter torus homomorphism f(t)=(t/log p mod 1)_(p in P0). Let t0=log(13/8), so at p=2 the leading real mantissa 13/8 lies strictly in (3/2,7/4), and at every odd p the mantissa lies strictly in (1,2). There is an open neighborhood U of f(t0) in the orbit closure H giving exactly these strict mantissa inequalities.

The times with f(t) in U are relatively dense; no rational independence is required. For a sufficiently small symmetric neighborhood V of 0 in H with f(t0)+V+V contained in U, compactness of H and density of the orbit give a finite cover H=union_i(f(t_i)+V), with fixed real t_i. For every T, choose i with f(T)-f(t_i) in V, so f(T-t_i+t0) in f(t0)+V. Continuity gives a uniform delta>0 such that [T-t_i+t0-delta,T-t_i+t0+delta] maps into U.

Take T=2 log M+C_S with C_S a sufficiently large fixed constant. The corresponding square-root interval [exp((T-t_i+t0-delta)/2), exp((T-t_i+t0+delta)/2)] then starts above M and has length >M for every i. It contains a representative s of the prescribed CRT class. Thus s is odd and log n=2 log M+O_S(1)=Theta(x). All divisors q above are smaller than (n-Y)/2 for sufficiently large x. If p<n/2 is an odd prime with n-2p<=Y, n odd square gives n-2p=3 mod 4 (as n=1 mod 4 and p odd), contradiction by part A. Since Y=Theta(log n log_3 n/log_4 n), the stated gap follows. The fixed-prime constraints are simultaneously realized:

For each odd p in S, choose e with p^e<n<2p^e. In Z_(p)[X], p^e F_n reduces to X^(p^e), and G_n=1+...+X^(n-1) is monic with constant coefficient 1. Even if p divides n, the resultant reduction remains valid and Res(G_n,X^(p^e))=1 for odd n (root multiplicities allowed). With F_n'=G_n, the usual discriminant identity gives disc(F_n)=n Res(G_n,F_n) (n=1 mod 4). Hence p^(e(n-1)) disc(F_n)=n Res(G_n,p^e F_n) is a square in Q_p: n=s², n-1 even, and the latter resultant is a unit congruent to 1 mod p.

For p=2, write Q=2^e with 3Q/2<n<7Q/4 and e>=3. Independently derive the required dyadic residue (cf. #4/#5). In R=Z_(2)[X]/(G_n), X^n=1 and multiplication by X has determinant 1. Modulo 8, X^(-Q) Q F_n equals 1+2B+4C, where
  B=X^(-Q/2)+3X^(Q/2),
  C=X^(-3Q/4)+X^(-Q/4)+X^(Q/4).
These are multiplication operators on the free rank n-1 module R. All omitted coefficients are divisible by 8. For j not divisible by n the trace of multiplication by X^j equals -1 (sum over all nonidentity nth roots); for j divisible by n it equals n-1. Therefore tr B=-4, tr C=-3, tr(B²)=6n-16. The second elementary determinant coefficient e2(B)=((tr B)^2-tr(B²))/2=16-3n is odd. The expansion in principal minors yields
  det(I+2B+4C)=1+2 tr B+4 tr C+4 e2(B) = 1 mod 8.
The normalization X^(-Q) has unit determinant 1. Thus Res(G_n,Q F_n)=1 mod 8. Since Q^(n-1) and n are rational squares, the odd-unit square criterion in Q_2 proves the second local assertion. This derives only the third-band formula needed here.

## C. Exact checks, status and next step

Run:
    python3 Yamamura/Research/superlog_nearhalf_gap.py 100 1000 10000

Python 3.13.5, SymPy 1.14.0. Finite replay uses z>=3 for tiny x, explicitly finds smooth patches by scanning primes 1 mod 4k above Y (the existence proof above uses Linnik for asymptotic cost). It uses exact CRT and integer power comparisons, choosing a representative satisfying the third dyadic band and first bands at 3,5,7,11; validates each offset by exact divisibility and strict size. Output columns x,z,Y,initially_uncovered,smooth_patches,modulus_primes,modulus_bits,degree_bits,verified_offsets:
    100 3 360 18 3 43 264 537 90
    1000 3 2933 68 4 236 2124 4394 733
    10000 3 27835 460 5 1689 20786 41628 6959
Nine independent integer resultants mod 8 for odd n=9..99 in the third dyadic band agree with the trace expansion. These are finite controls, not a test of asymptotic constants. The first examples use very small z; do not infer the asymptotic formula numerically from them.

Lean candidate SuperlogNearhalfGap.lean isolates the elementary covering implication; Lean and repository tests/verify NOT RUN, local executables lean/lake/elan absent. First run lake exe cache get; lake env lean Yamamura/Research/SuperlogNearhalfGap.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py. Remaining formal obligations include quantitative CRT, analytic estimates (Brun–Titchmarsh/Linnik/Mertens/PNT), compact torus recurrence, and the resultant/determinant bridge to #24. Do not mark the analytic claim formal. First unresolved mathematical goal for the TARGET remains pointwise existence of some nonsquare local class outside these excluded prime windows. Enlarging offset windows can evade this construction; an unbounded search or a global arithmetic route is needed. This result does not say that the least witness has this lower bound among all primes.

Sources for analytic inputs: [Brun–Titchmarsh inequality, Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Brun-Titchmarsh_theorem); [Thorner–Zaman, Refinements to the prime number theorem for arithmetic progressions, arXiv:2108.10878](https://arxiv.org/abs/2108.10878) (includes Linnik and Brun–Titchmarsh); [Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39](https://math.colgate.edu/~integers/z39/z39.pdf) (target context).
