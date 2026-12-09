# Singular second leading digit: a Fermat-quotient valuation certificate

Refs #1, #2, #11. Primary role: mathematical research; target node,
exploration. Candidate proof; the stationary first-order nilpotent Taylor congruence is Lean verified, while the explicit coefficient congruence and resultant valuation are not. No changes to the route.

## Theorem candidate

Let n>1, n=1 mod 4, p>=5 prime, p not dividing n, q=p^e with
e>=1 and 2q<=n<3q. Suppose (-2)^n=1 in F_p. Set
r=floor(n/p^(e-1))-2p (0<=r<p),
Q_p(3)=(3^(p-1)-1)/p, and define in F_p

    C = [e=1] + 3 Q_p(3) + 4 sum_{i=1}^r (-2)^i/i.

If C != 0 then v_p(disc(F_n)) = 1-e(n-1), hence the discriminant is
nonsquare. If C=0 then the valuation is at least 2-e(n-1); no parity
conclusion follows. This explicitly treats a singular case in #2,
without computing a degree-n resultant or performing Hensel lifting.

## Proof

Let A=q F_n and G_n=1+X+...+X^(n-1). Over Z_(p), A is integral.
Modulo p it is H(X)^q, H=X+X^2/2. G_n is separable because p does
not divide n; its only common root with H is -2, since 0 is not a root
and -2 != 1 for p>=5. Thus G_n has precisely one linear common factor.
Hensel gives its unique root alpha in Z_p with alpha=-2 mod p; all
other factors give a unit resultant. Since A'=q G_n, the Taylor
congruence A(alpha)=A(-2) mod p^2 holds (higher terms have integral
coefficients). The abstract first-order nilpotent stationary congruence used
here is kernel-checked in `Yamamura.Research.StationaryTaylorCongruence`;
its instantiation in the Hensel-factor quotient is not yet formalized. Therefore the resultant has valuation 1 exactly when
A(-2)/p is nonzero modulo p.

To compute A(-2) mod p^2, write x=-2. Only k with v_p(k)>=e-1
contribute, besides the constant. The k=q,2q contribution is
T+T^2/2 where T=x^q. As x^q=x^p mod p^2 for all e>=1
(by Fermat and the binomial theorem), T=-2-2p Q_p(2) mod p^2.
Consequently T+T^2/2=2p Q_p(2) mod p^2.

The k=p^(e-1) i with p not dividing i contribute
p sum_{1<=i<=2p+r,p∤i} x^i/i modulo p^2. Split into the two complete
blocks and the partial block; x^p=x mod p. The sum modulo p is
(1+x)L_p(x)+x^2 sum_{i=1}^r x^i/i, where
L_p(x)=sum_{i=1}^{p-1} x^i/i.
From the binomial theorem,
p L_p(x)=1-x^p-(1-x)^p mod p^2 (using p-integral inverses).
At x=-2 this yields L_p(-2)=2 Q_p(2)-3 Q_p(3) mod p.
Combining with 1+x=-1 and x^2=4 cancels Q_p(2).
The constant q contributes p[e=1] mod p^2. Hence A(-2)=p C mod p^2.
Finally disc(F_n)=n q^(-(n-1)) Res(G_n,A) for n=1 mod 4, giving
the claimed valuation. The published alternating-group containment
then implies the target for these degrees; it is a separate formal
obligation.

## Infinite square families, including the difficult dyadic quarter

For every prime p=3 mod 8, p>=11, (-2/p)=1 and p-1 has exactly one
factor of 2. Thus h=ord_p(-2) is odd. For e>=2 the p values C(r)
are independent of e; C(r+1)-C(r)=4(-2)^(r+1)/(r+1) is nonzero for
0<=r<p-1, so at least floor(p/2) are nonzero. Fix any such r.
The interval [(2+r/p)p^e,(2+(r+1)/p)p^e) has positive relative length.
Choose odd s divisible by h but not by p (e.g. s=h(2pj+1)).
Then n=s^2 has p∤n and h|n; the consecutive such squares have gap
O(s), so every sufficiently large interval of this fixed relative
length contains a suitable n.

In fact infinitely many such intervals overlap the difficult
dyadic band [3*2^k/2,7*2^k/4) in a subinterval of length c*p^e
for some constant c>0. To see this, let a=2+r/p and b=a+1/p.
Fix a<t<b and choose a scale ratio lambda with 1.5<lambda*t<1.75.
Since log_2(p) is irrational, the fractional parts of e log_2(p)
are dense and recur infinitely often. Choosing k so that p^e/2^k
is near lambda (adjusting by powers of 2 as needed) gives the claimed
overlap around t*p^e, with a fixed relative margin. The square-gap
argument applies to these overlaps. Thus infinitely many odd square
degrees left by the dyadic method have an odd valuation at p in
a previously singular local test. There are infinitely many eligible
p by Dirichlet's theorem, though no claim of uniform coverage of n.

## Verification and limits

V8 exact integer arithmetic: all 253 eligible (n,p) pairs with
5<=n<=15000, n=1 mod 4, 5<=p<=97 prime matched the direct A(-2)
mod p^2 calculation; 12 independent full geometric-quotient
multiplication determinants mod p^2 for n<=400 matched the
valuation-one criterion, including zero C controls (245,11),
(265,11), (345,11). Example n=25,p=11 has e=1,r=3,C=5,
v_11(disc)=-23; it is in the unresolved dyadic quarter.
This is not a new degree relative to #2's combined finite search,
but a new explicit witness in its singular case.

Replay: node Yamamura/Research/singular_second_digit.js
The arithmetic of the replay is exact (all intermediates are safe
integers for the specified bounds). V8 evaluation run; standalone
Node version, Lean 4.36 and standard repository checks not run
(container execution returned a transport error).
First unresolved Lean goal: establish the explicit coefficient
identity A(-2)=p C mod p^2 over Z_(p), including finite-log binomial
congruence. Then formalize the stationary Hensel factor and resultant
valuation, followed by the elementary irrational rotation argument.
Next commands: lake exe cache get; python3 -m unittest discover -s tests;
python3 scripts/verify.py. No formal declaration or linked edge claimed.
Remaining obstacles: C=0 needs higher lifts; m>=3 and p|n are not
treated; the infinite families do not cover every square degree.
