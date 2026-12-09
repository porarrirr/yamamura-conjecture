# Finite-log zeros and eventual periodicity of every ramified local squareclass

Refs #1 (target/exploration), #12/#40/#42 (identity and shallow transfer),
#105/#110 (second layer), #113/#116 (even-orbit parity), especially #122
(the nonzero finite-log staircase). Primary role: mathematical research.
Candidate proof; not Lean-verified. No graph, Target, or route changes.

## 1. Complete nonidentity staircase

Let p be any odd prime, m positive and prime to p, a>=1, n=m p^a,
h=floor(log_p m), A=p^(h+a) F_n. Work in the p-adic splitting field,
with v(p)=1. For a nonidentity tame m-th root omega and wild root xi
of exact order p^j (1<=j<=a), put k=a-j+1. Define

    L_1(X)=sum_(r=1)^(p-1) X^r/r in F_p[X],
    delta(omega)=1 if L_1(bar omega) != 0;
                 2 if L_1(bar omega)=0 and bar omega not in F_p;
                 3 if L_1(bar omega)=0 and bar omega in F_p.

Then

    v(A(omega xi)-A(omega)) = h+2k+delta/(p-1).

All three cases occur for odd m (direct checks below). This extends #122
to every nonidentity tame root, including its previously excluded
finite-log zeros. For p=3, only the first case can occur.

Proof: retain the exact layer expansion of #122, which follows by
partitioning positive indices according to their p-valuation. For
t=omega^(p^a), u_i=z^(p^(a-i)), z=omega xi,

    A(z)=p^(h+a)+p^h H_m(t)+sum_(i=1)^a p^(h+2i) T_(i,t)(u_i),
    T_(i,t)(U)=sum_(1<=r<p^i, p∤r) U^r
                  sum_(b=0)^(m-1) t^b/[p^i(bp^i+r)].

H_m here is the rational harmonic polynomial sum X^r/r, not F_m.
The inner sum is integral since sum_b t^b=0 and the denominators
bp^i+r are p-units. Expanding them one digit further gives the
reduction

    bar T_(i,t)(U)=m/(1-bar t) G_(p^(i-1))(U^p) L_2(U),
    L_2(U)=sum_(r=1)^(p-1) U^r/r^2,
    G_N(U)=1+U+...+U^(N-1).

Indeed sum_b b t^b=-m/(1-t); group the nonzero residues of r mod p.
The factor G_(p^(i-1))(U^p) is nonzero at the reduction of
u_(i,0)=omega^(p^(a-i)): the numerator and denominator in its
geometric-sum expression are differences of 1 and nonidentity
tame roots. Its derivative is identically zero in characteristic p.

The crucial new observation is

    L_1'(X)=(X^(p-1)-1)/(X-1).

Thus at a nonzero root alpha of L_1 different from 1, its multiplicity
is 1 if alpha is not in F_p, and 2 if alpha is in F_p. For the latter,
L_1' has a simple zero there because X^(p-1)-1 is separable. This
implies exact multiplicity two of L_1 there for p odd, by the Taylor
coefficient of degree two. For p=3, L_1=X-X^2, which has no such zero.

Since U L_2'(U)=L_1(U), the reduction of the derivative of T_(i,t)
has exact order of vanishing delta-1 at bar u_(i,0). Frobenius
preserves the classification of omega. In characteristic p, the
Taylor coefficients of T_(i,t) at u_(i,0) of degrees 1,...,delta-1
are therefore divisible by p, and its degree-delta coefficient is
a unit. This uses delta<p, so the coefficients in degrees through
delta are obtained from the derivative with invertible integers.

For i<k, u_i=u_(i,0) exactly. At i=k their ratio is a primitive p-th
root lambda, so v(u_k-u_(k,0))=1/(p-1). The term of degree delta
in the Taylor difference has valuation delta/(p-1), strictly below
1: delta=1 for p=3 and delta<=3<p-1 for p>=5. Lower-degree terms
have valuation at least 1+1/(p-1), higher-degree terms strictly
larger than the delta term. The layers i>k have valuation at least
h+2k+2 in their differences, since T is integral. The unique
minimum proves the asserted formula. No assumption about H_m(t)
or the depth of the tame singularity is required.

## 2. Exact valuation and unit on every nonidentity orbit

Let s=v(A(omega)). It is an integer because omega lies in an
unramified extension. It is finite: F_n has no zeros at roots
of unity in characteristic zero. For completeness, if F_n(z)=0
and |z|=1, the identity

    (1-z)F_n(z)=1-sum_(l=2)^n z^l/[l(l-1)]-z^(n+1)/n

makes 1 a convex combination of those unit complex numbers.
For n>=2 equality forces z^2=z^3=1, hence z=1, where F_n(1)>0.
This also proves nonvanishing after algebraic embedding into Q_pbar.

The difference valuation in section 1 is nonintegral, so

    v(A(omega xi))=min(s,h+2k+delta/(p-1)).

Let f be the degree of the tame Frobenius orbit, e_j=(p-1)p^(j-1),
and let u be the residue of A(omega)/p^s in F_(p^f)^*.
The full orbit's contribution, including j=0, to v(Res(G_n,A)) is

    f [s+sum_(j=1)^a min(e_j*s,e_j*(h+2(a-j+1))+delta*p^(j-1))].

Modulo 2 this is

    f (s+delta*C),  C=min(a,max(0,floor((s-h-1)/2))).

In particular on a nonsplit finite-log-zero orbit (delta=2)
the wild layers never alter valuation parity, at ANY depth.
On a split finite-log-zero orbit (delta=3) the threshold count
is the same as in #122, but the fractional valuations differ.

The normalized unit of the full orbit product is Norm_(F_(p^f)/F_p)(u).
To justify this, first take the product over all primitive wild roots
at one tame root. On the integer branch A(omega xi)/p^s reduces to u,
so its leading residue is u^e_j. On the fractional branch the
leading term is p^(h+2k) times a tame unit times
(lambda-1)^delta, where lambda ranges over primitive p-th roots
each p^(j-1) times. Their shifted product is p, so after removing
the exact p-power the residue is again a tame unit to the e_j
power. All error terms reduce to 1 after taking ratios to the
leading term. Now take the remaining unramified norm; e_j is a
multiple of p-1, so every such normalized wild unit becomes 1.
Only the j=0 unit remains. This reasoning handles all three
delta values, and also shows why a fractional valuation alone
does not imply a nonsquare discriminant.

## 3. Identity fiber (all odd p, no nonsingularity hypotheses)

Let s_1=v(A(1)). For xi of exact order p^j, with pi=xi-1, the
Taylor identity from F_n'=G_n is

    A(xi)-A(1)=p^(h+a) sum_(l=1)^n binom(n,l) pi^l/l.

For b=v_p(l) the lower bound on the valuation of a term is
h+2a-2b+p^b/e_j, using binom(n,l)=(n/l) binom(n-1,l-1).
This bound is strictly decreasing up to b=j and increasing
thereafter: the difference for b->b+1 is -2+p^(b-j+1).
For b=j it is attained uniquely at l=p^j because
binom(n-1,p^j-1) is a p-unit (in its product formula n-i and i
have equal valuation for 1<=i<p^j). Hence

    v(A(xi)-A(1))=h+2(a-j)+1+1/(p-1).

This is nonintegral, so the valuation of A(xi) is its minimum with
s_1. Summing e_j times that minimum over j=1,...,a yields the
identity-fiber parity

    C_1=min(a,max(0,floor((s_1-h)/2))).

There is no j=0 factor here because G_n omits z=1.
All its wild normalized units equal 1 mod p by the same norm
argument (on the fractional branch Norm(pi)=p and its exponent is
p^j). This rederives the identity part of #42 for every odd p.

## 4. New consequence: eventual period divides four for every fixed ramified prime

Fix odd p and odd p-free m. For each t in mu_m, define a p-adic
constant in its unramified field. For t != 1, use the inverse
Frobenius on mu_m to set

    K_t=H_m(t)+sum_(i>=1) p^(2i) T_(i,t)(t^(p^(-i))).

The notation t^(p^(-i)) means the unique m-th root whose p^i-th
power is t. The series converges since T is integral and its
tail after i=a has valuation >=2(a+1).
For t=1 set

    K_1=H_m(1)+sum_(i>=1) p^i U(mp^i),
    U(N)=sum_(1<=r<=N,p∤r) 1/r.

The latter identity follows from H_(pN)(1)=H_N(1)/p+U(pN).
Each complete p-block in U(mp^i) sums to zero mod p by
pairing r and p-r, also at p=3. Its tail after a therefore has
valuation >=a+2. (For p>=5, #42 gives a stronger bound.)

For each a, match t to omega=t^(p^(-a)). Both definitions give

    A(omega)/p^h=p^a+K_t+error,

where the error has valuation >a. The constants and error terms
are compatible with tame Frobenius, so valuations and norm units
are independent of the choice of representative of an orbit.

If K_t != 0, set b_t=v(K_t). For all a>max(b_t,0), the tame
valuation s_t=h+b_t and the normalized tame residue stabilize
exactly (the residue is K_t/p^b_t mod p). If K_t=0, for every a
one has s_t=h+a and normalized tame residue 1.
This is a dichotomy, not an assumption that the constants are
nonzero.

For odd n, the discriminant identity is

    D_n=(-1)^(n(n-1)/2) n p^(-(h+a)(n-1)) Res(G_n,A).

Its valuation parity is a plus C_1 plus the sum of the
nonidentity contributions f(s_t+delta*C) from section 2.
Its normalized unit is (-1)^(n(n-1)/2) m times the product
of the nonidentity tame norm units, reduced mod p.
These give the exact local squareclass (valuation mod 2 and
unit Legendre symbol determine it for odd p).

There are finitely many tame orbits. Once a exceeds every finite
b_t and is large enough that the threshold counts of the
nonzero K_t branches are constant, advancing a by four:
* leaves every nonzero-constant contribution fixed;
* on zero-constant branches adds four to s_t and two to each
  threshold count, leaving parity fixed;
* leaves all normalized units, the discriminant sign, and a mod 2 fixed.

Therefore the sequence of squareclasses of D_(m p^a) in
Q_p^*/Q_p^{*2} is eventually periodic with period dividing four,
UNCONDITIONALLY, even if some K_t vanish. If every K_t is nonzero,
the period divides two. In particular for fixed odd square m the
p-adic witness status on the even-exponent square degrees is
eventually periodic in a with period at most four (constant along
each of the two classes 0 and 2 mod4). This does not force a
nonsquare value on either class and does not assert effective
detection of an identically zero p-adic constant.

The proof also gives finite certificates for stabilization whenever
a truncation of K_t has finite valuation strictly below the tail
bound. It suffices to compute each such valuation and leading
residue and the three finite-log classes, not to compute enormous
degree discriminants for increasing a.

## 5. Independent computations and remaining obligation

Replay with Python 3.13.5 / SymPy 1.14.0:

    python3 Yamamura/Research/check_finite_log_zero_staircase.py
    python3 Yamamura/Research/check_finite_log_zero_staircase.py --scan

Local equivalent base script passed (3.19 s, 130692 KiB): factorization
of L_1 at all 24 odd primes below 100, with 135 simple and 46 double
nontrivial irreducible factors and independent irreducibility checks;
11 direct difference evaluations in the Eisenstein basis
1,pi,...,pi^(phi(p^j)-1), including all three delta cases and lower
wild levels j<a; 42,328 integer parity comparisons.

Example genuinely split finite-log zero: p=59, omega reduces to 4
or 5 (each order 29), m=29. At a=j=1 the valuation in units of
1/58 is 119 (2+3/58), not 117 (2+1/58). For a=2,j=1 it is
235 (4+3/58). Example nonsplit: p=11, m=3, omega is a primitive
cube root; at a=j=1 the valuation in units of 1/10 is 22
(2+2/10), not 21. At a=2,j=2 the valuation in units of 1/110
is 242. These are actual polynomial differences, not just synthetic
thresholds. No claim that these examples have s above the thresholds.

Separate equivalent bounded scans checked all odd p-free m divisible
by the root order for all odd-order split finite-log zeros at
(p, m bound)=(59,10^6),(83,500000),(179,300000), and the
primitive cubic tame root at (11,10^6). They found no corrected deep
seed H_m(t)+p^2 T_(1,t)(t^(p^(-1)))=0 mod p^3 in those scopes
and no square m with v(H_m(t))>=1. The cubic scan tested 151515 m.
The split scans used exact modular inverse sums and Teichmuller
lifts. No inference about untested primes, tame roots, or larger m.
The committed checker adds these scans under --scan; equivalent
components, not the assembled checkout, were executed.

Lean/lake/elan unavailable. Cache, Lean, repository tests and verify.py
NOT RUN. No formal or linked graph claims. First formal goal:
finite-field derivative identity L_1'=G_(p-1), simple roots of
X^(p-1)-1, and Taylor multiplicity of T via its derivative. Then
connect #122's block expansion and prove the dominant Taylor term
for delta=1,2,3. For periodicity, formalize the p-adic Cauchy tails
and finite orbit valuation/unit formulas (including #42 identity).
Next commands on Lean-enabled checkout:

    lake exe cache get
    python3 Yamamura/Research/check_finite_log_zero_staircase.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining mathematical goal: show that for each arbitrary odd square
degree some prime has nonsquare local discriminant, or find a global
obstruction. The new periodicity theorem gives no such existence
assertion. Try effective nonvanishing/leading-residue bounds for
K_t and exploit squareclass stabilization to find new square towers;
a fixed ramified prime can be locally square on both even classes
(e.g. m=1). No proof or refutation of Yamamura's full conjecture.
