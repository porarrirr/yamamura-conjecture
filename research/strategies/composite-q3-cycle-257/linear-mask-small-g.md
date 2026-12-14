# When linear norm masks detect every possible composite squareclass

For #871. This extends the **completeness direction** of #899 to
certain composite roots, including prime powers. It neither exhibits
a negative mask for every degree nor bounds its coefficient height.
This is a paper proof and an optional small-g calculation, not a
Lean verification.

## Exact statement

Let n=m^2 with m>=3 odd, M the greatest power of 2 at most n, and
3M/2<=n<7M/4. Use the entire positive integer
W=product_{d|n,d>1} W_d, W_d=Res(Phi_d,L_n F_n), as in #539.
For each prime q|m take the masks

    B=1+8uX,   D_q(u)=Res(Phi_q,B)=Phi_q(-8u),   u in Z.

Admissible means gcd(D_q(u),W)=1. Put g=gcd_{q|m}(q-1).
In either of the following cases W is nonsquare **if and only if**
some admissible mask has Jacobi symbol (W/D_q(u))=-1:

* every prime divisor of m is 3 mod 4;
* g<72 (arbitrary mixture of prime classes).

In particular for g=2 no computation is needed. The theorem
allows q and any rational prime under test to ramify in other
packets. The proof does not assume the residual Band-2 condition.

## What is tested at one prime

The finite-field input is exactly the h=1 case of the
"Elementary finite-field lemma" of #899,
research/strategies/cyclotomic-parity-masks.md. It does not
depend on the degree n or the product W. For distinct odd primes
p,q, Phi_q on F_p never takes a nonsquare value exactly when

    p-1 divides q-1,      (q/p)=+1.

Here is a short verification. If q divides p-1 choose lambda
of order q. Under the no-negative hypothesis, outside mu_q,
the identity (1-t)Phi_q(t)=1-t^q gives
chi((1-t)(1-lambda t))=+1. The sum over F_p is -1: the ratio
(1-lambda t)/(1-t) runs through all values except lambda,
which is square. But at least two terms inside mu_q vanish, so
the sum is at least p-2q+2>0, impossible.

Otherwise q is coprime to p-1. With d=(p-1)/2 the hypothesis
gives (1-t^q)^d=(1-t)^d everywhere. On F_p^* the support
0,...,d is therefore permuted by multiplication by q mod p-1:
all binomial coefficients are nonzero and reduced powers are
independent. The least residue r of q lies in 1,...,d. If r>1
then r<d by coprimality, and multiplying floor(d/r)+1 by r
lands strictly between d and 2d, impossible. Thus r=1. Away
from 1 the value of Phi_q is then 1, and at 1 it is q, proving
both directions. For p=q, separately, Phi_q(t)=(t-1)^(q-1)
mod p; all nonzero values are squares.

The W_d are odd by the unique maximal 2-power denominator and
positive by conjugate pairing. D_q(u) is positive and 1 mod 8.
If v_p(W) is odd and Phi_q can be negative at p, choose -8u
to give such a value there, and u=0 modulo every other prime
dividing W. CRT gives an admissible mask, and reciprocity gives
(W/D_q(u))=(D_q(u)/W)=-1. This is an existence proof *given*
the odd valuation, not an efficient construction. Conversely
any such Jacobi sign precludes a square W.

Call p hidden if every available Phi_q misses it. If every
admissible sign is positive, all odd-valuation primes must be
hidden. For each hidden p, p-1 divides g, including the tautology
p-1 divides q-1 when q=p. In particular p<=min_{q|m} q.

## The two elementary global checks

In strict Q3 one has W=1 mod 8 by #168/#227 (also the
determinant calculation of #908 with a=n and a=1). Briefly,
shift M F_n on X^a=1 by X^(-M); the product of the shifts
is 1 for odd a. The circulant is I+2A+4C mod 8, where A has
shifts -M/2,+M/2 with coefficients 1,1/3 and C has shifts
-3M/4,-M/4,+M/4 with odd coefficients. For a=n neither A
nor C has trace, and the second elementary coefficient of A
is -n/3. Thus the determinant is 1-4n/3=5 mod 8; evaluation
at a=1 also gives 5. Their quotient is 1. Replacing M by L_n
multiplies the quotient by an odd unit to the even power n-1.

If 3 does not divide n, also W=1 mod 3. Indeed up to a unit
the reduction is a Frobenius power of X or X(1-X), and the
products at nontrivial n-th roots are 1 and n=1 mod 3.
The scalar again has even exponent. This only needs the
unramified special case of the stronger statement in #569.

## All degree primes 3 mod 4

For hidden p and q|m with q!=p, we have p=3 mod 4 since
p-1 divides q-1. As (q/p)=+1, reciprocity yields (p/q)=-1.
Consequently every W_d with q|d has even v_p. Indeed its
absolute norm factors via Q(zeta_q), where p is unramified
of even residue degree ord_q(p); all valuations in the
intermediate norm have this even multiplier. This applies even
when p divides d and ramification occurs higher up.

So any hidden odd valuation must come from a pure p-power
index. Then p divides m, hence p is its least prime divisor,
and p=3 mod 4. A sole such odd-valuation prime contradicts
W=1 mod 4. This proves the first claim. Independently, for
g=2 the sole possible hidden prime is 3, excluded in the same
way without conditions on the other prime classes.

## Arbitrary degree primes with g<72

Suppose a hidden p has odd valuation in some W_d. We have
p<=71. Write d=p^a t with p not dividing t. If t>1 then:

1. Every q|t is 1 mod p-1. Thus gcd(t,p-1)=1.
2. The residue degree f=ord_t(p) is odd, by factoring the
   norm via Q(zeta_t) as above. In particular f>1.
3. A primitive t-th root is a zero of H_b(X)/X over F_p,
   where b=floor(n/p^floor(log_p n)) and
   H_b=sum_{j=1}^b X^j/j. Indeed p<=min_{q|m} q<=m<n,
   so only the highest p-depth denominators survive, and
   Frobenius preserves order t. If a>0, Phi_d reduces to
   Phi_t^phi(p^a), which gives the same necessary condition.
4. Its irreducible polynomial has odd degree f and constant
   coefficient -1: its root norm in F_p^* has order dividing
   both t and p-1.

The optional checker excludes all four conditions together.
It factors b H_b/X for all 19 odd primes p<=71, all 618
digits 1<=b<p, verifies the products and checks every nonlinear
factor by the Frobenius irreducibility criterion. Of 2,135
distinct-by-cell factors, keep odd degrees f>1 with constant
-1. Let A be p^f-1 with all prime divisors of p-1 removed.
The root must satisfy X^A=1. The ten remaining factors each
have a displayed prime r dividing A, r not 1 mod p-1, such
that X^(A stripped of r) is not 1. Thus r divides t, a
contradiction. The largest r uses Lucas's primality criterion,
the others trial division.

Hence only t=1 is possible. Again p must divide m and be its
least prime divisor. If it alone has odd valuation, W=1 mod 8
forces p=1 mod 8. Among primes <=71 only 17 and 41 remain.
In these two cases 3 does not divide m, but p=2 mod 3,
contradicting W=1 mod 3. This proves the bounded-g clause.

Replay from this directory with Python 3.12.16 / python-flint
0.9.0 (FLINT 3.6.0), assertions enabled; observed wall time
below one second:

    python3 -B linear-mask-small-g.py

Expected summary: 19 618 2135 10. No scan of the exponents of
m is needed. This does not address all larger g, and even in
these classes the essential missing step remains **forcing**
one negative mask without assuming an odd valuation.
