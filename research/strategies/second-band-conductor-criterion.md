# A valid second-band conductor criterion, including singular primes

Refs #1 (target, exploration), #2/#151 (second band), #141/#161
(nonsquare seed / private primes), #178 (conditional nonsquare-degree
bound). Primary role: mathematical research. Target, graph and route
unchanged.

## Claims

Let n>1 be an odd square and C=(2^n+1)/3. Suppose d>1 is its squarefree
part, so the real quadratic field K=Q(sqrt(d)) has discriminant
Delta=4d (indeed C=3 mod 8). Write x=n/2, y=n/3.
The sufficient condition below assumes RH for zeta and GRH for zeta_K,
or simply the stated explicit prime ideal error bounds. For each
constant
\[
 c < \frac{\pi}{3(1/\sqrt2+1/\sqrt3)} \approx 0.81528,
\]
all sufficiently large such n with log Delta <= c sqrt(n)/log n admit
a nonsquare-discriminant witness p in (n/3,n/2). This is not a
claim that the conductors of the actual seeds satisfy the hypothesis.

Two distinct points about #178's square-degree discussion:
* A character nonresidue for d is not automatically a witness for C.
  Primes dividing C to even valuation are unramified for K and could
  be inert; they must be excluded when invoking the reduction mod p.
  In this band such a prime must be Wieferich to base 2.
* The elementary bound log Delta=O(n) does not by itself imply
  log Delta=Theta(n), or even the requisite lower bound.
  Under abc one does get log Delta=(log 2+o(1))n (proof below).
  No unconditional asymptotic lower bound of this form is used here.

## Singular-prime count and its valuation refinement

In this interval p>3 for the large-n criterion and p does not divide
n because 2<n/p<3. The normalized reduction is the second-band
one: H_2=X(X+2)/2 and
G_n(-2)=(2^n+1)/3 for odd n. The even scalar exponent n−1
and the square n do not alter the local unit character.
Thus p not dividing C and (d/p)=-1 suffices.

If p divides C, write ord_p(2)=2r. Then r|n, r odd and
p=1 mod 2r. At a fixed r the distinct such primes divide 2^r+1,
so the sum of their logs is at most r log 3. Counting their
progression positions up to x also gives x log x/(2r). Therefore
\[
 S:=\sum_{y<p\le x,\ p\mid C}\log p
 \le S_*(n):=\sum_{r\mid n}\min\{r\log 3,\ x\log x/(2r)\}
 \le \tau(n)\sqrt{x\log x\log 3/2}=o(n).
\]
The elementary divisor bound tau(n)=O_epsilon(n^epsilon) suffices.
Because p does not divide n and 2r|p−1, odd-prime LTE applied first
to 2^r+1 and then to 2^(2r)−1 gives
\[
 v_p(C)=v_p(2^r+1)=v_p(2^{p-1}-1).
\]
In particular any singular p with even positive valuation is a
Wieferich prime (and has order 2 mod 4). Let S_odd,S_even denote
the two log sums according to valuation parity.

## Explicit comparison

For x,y>=100 put
\[
 E_{\mathbb Q}(z)=\sqrt z\,\log^2z/(8\pi),\quad
 E_K(z)=\sqrt z\left[(\log z/(2\pi)+2)\log\Delta+
                   2(\log^2z/(8\pi)+2)\right].
\]
These are [Schoenfeld, Thm. 10](https://www.ams.org/mcom/1976-30-134/S0025-5718-1976-0457374-X/S0025-5718-1976-0457374-X.pdf)
and [Grenié–Molteni, Cor. 1.2](https://arxiv.org/pdf/1312.4463),
with the stated hypotheses. Let
P_*(x)=(log 4)(sqrt(x)+(log_2 x)x^(1/3)), an upper bound for
the rational higher-prime-power log sum (as in #178).
The following strictly sufficient inequality is valid:
\[
 x-y > E_K(x)+E_K(y)
       +2(E_{\mathbb Q}(x)+E_{\mathbb Q}(y)+P_*(x))
       +S_{\rm odd}+2S_{\rm even}.
\]
One may replace the last two terms by 2S_*(n) without factoring C.
Indeed if there is no witness, every nonsingular prime in the band
splits, ramified singular primes contribute log p, and unramified
singular primes contribute at least zero to the prime-ideal sum.
Consequently psi_K(x)-psi_K(y) is at least
2(theta(x)-theta(y))−S_odd−2S_even. Insert the explicit lower
bound for the theta difference to get the criterion.
When log Delta <= c sqrt(n)/log n, the Delta-dependent leading
term is at most (c/(2pi))(1/sqrt 2+1/sqrt 3)n+o(n), and all
other terms are o(n). The main gap x−y=n/6 yields the claimed
constant. No other part of the conjecture follows from this bound.

## What abc predicts for this particular application

Write 2^n+1=3 d u². Since rad(3 d u²)<=3d u
= sqrt(3d(2^n+1)), the abc estimate on (1,2^n,2^n+1) implies
2^n+1 <<_epsilon (2 sqrt(3d(2^n+1)))^(1+epsilon).
Taking logs gives, for every epsilon>0,
\[
 \log d\ge \frac{1-\epsilon}{1+\epsilon}\log(2^n+1)-O_\epsilon(1).
\]
Combine with d<=C and then let epsilon tend to zero. Thus abc
predicts the actual square-degree seed conductor is exponentially
larger than the sufficient GRH-only range. This concerns this
generic prime-ideal comparison, not the possibility of a
different argument under GRH exploiting the explicit seed.

## Exact finite replay and limits

Run: node Yamamura/Research/second_band_conductor_criterion.js.
Hosted V8 exact modular replay for 250 odd roots 3<=s<=501:
323,277 band-prime pairs, 57 singular pairs with verified order
and LTE exponent, maximum four singular primes per degree,
and no even-valuation singular pair in scope. 248 roots have a
second-band witness there; 3 and 5 do not. This tests the local input only, not the analytic
inequality, actual conductors in general, or the abc prediction.
Standalone Node, Lean, cache, standard tests and verifier not run.
The odd-prime plus-one LTE lift is kernel-checked in `Yamamura.Research.SingularOrderLTE`.
First remaining formal goal: the multiplicative order implication and exact Wieferich match
for singular p, followed by the existing band-two bridge.
Next: lake exe cache get; python3 -m unittest discover -s tests;
python3 scripts/verify.py.
