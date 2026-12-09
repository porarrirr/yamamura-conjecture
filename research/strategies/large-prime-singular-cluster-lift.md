# Singular large-prime clusters: a valuation lift

Refs #1; mathematical research, complementary to #2. Candidate; the finite-field inverse-sum cancellation used in the reduction is Lean verified, but the cluster valuation lift is not.
This treats n=m p^a, p an odd prime, 1<=m<p, a>=1, m odd. In contrast to
the mod-p unit test, it can certify nonsquareness when the normalized
resultant is divisible by p. See Cullinan–Gajek-Leonard (2025), equations
(2), (6), Theorem 5 and section 5, for the earlier reduction.

## Claim and proof

Write H_m(T)=sum_{j=1}^m T^j/j, G_m(T)=sum_{j=0}^{m-1} T^j,
B(T)=H_m(T)+delta*p where delta=1 if a=1 and 0 otherwise.
Set u=v_p(Res(G_m,B)), w=v_p(B(1)); these are nonnegative integers
(with infinity allowed at zero). Let A=p^a F_n, R=Res(G_n,A).
Assume u<=1 and either w<=1 or a=1. Then

    v_p(R) = p^a u + c,
    c = (p^a-1)w if w<=1,
    c = p if a=1 and w>=2.

Consequently v_p(disc(F_n))=a-a(n-1)+p^a*u+c.
An odd value proves nonsquareness; for n>1 the published alternating-group
containment then implies the target instance. That containment is a
literature dependency, not a Lean theorem in this PR.

Proof: use the normalized extension of v_p to an algebraic closure of Q_p.
Every n-th root is uniquely z=omega*xi where omega^m=1 and xi^(p^a)=1.
The m-th roots lie in an unramified extension because p does not divide m;
xi reduces to 1 in the residue field. Since p^a<=n<p^(a+1), the
coefficients of A are integral. Splitting k by v_p(k) gives

    A(z) = H_m(omega^(p^a)) + delta*p
         + p * sum_{1<=j<=mp, p does not divide j} z^(p^(a-1)*j)/j
         + E,   v_p(E)>=2.

For a=1 the constant p is included in delta*p; for a>=2 the constant
p^a belongs to E. All terms with v_p(k)<=a-2 also belong to E.

If omega != 1, group j=r+lp (1<=r<p, 0<=l<m). Since
z^(p^a)=omega^(p^a), the inner coefficient sum is

    sum_l omega^(p^a*l)/(r+lp) == (1/r) sum_l omega^(p^a*l) = 0 mod p.

This congruence takes place in the unramified integer ring and therefore
is divisibility by p, not merely by a uniformizer in the ramified field.
Thus A(z)-B(omega^(p^a)) has valuation >=2. The individual valuations
of B at nontrivial m-th roots are nonnegative integers and sum to u;
u<=1 ensures each is <=1. Hence v_p(A(z))=v_p(B(omega^(p^a))).
Raising omega to p^a permutes the m-th roots. Each nontrivial omega
has p^a choices of xi, giving total p^a*u.

If omega=1, reduction modulo the maximal ideal gives

    sum_{j, p does not divide j} z^(p^(a-1)*j)/j
      -> m * sum_{r=1}^{p-1} 1/r = 0 in F_p.

(The inverses permute F_p^*, whose sum is zero for odd p.)
The Lean 4.36 module `Yamamura.Research.HarmonicFiniteField` kernel-checks this inversion-reindexing cancellation in the form
`zmod_sum_inv_eq_zero_of_odd_prime`; the embedding of this fact into the p-adic reduction is not yet formalized.
Thus v_p(A(z)-B(1))>1. If w<=1, all p^a-1 nontrivial xi
have valuation w, giving c=(p^a-1)w.

For a=1 and w>=2, xi !=1 is primitive p-th, t=xi-1 has
valuation 1/(p-1) (Eisenstein for Phi_p(1+T)). Exactly
A(xi)=B(1)+p S(xi), where S(T)=sum_{1<=j<=mp,p does not divide j} T^j/j.
S(1) is divisible by p, S'(1)=m(p-1) is a p-adic unit, and all
higher Taylor coefficients are integral. Thus
A(xi)/p = B(1)/p + S(1) + m(p-1)t + O(t^2)
has valuation 1/(p-1): both constant terms have valuation >=1,
strictly larger than that of t, and the higher terms have larger
valuation. So the p-1 roots contribute (p-1)*(1+1/(p-1))=p.

Finally G_n is monic and its roots are precisely the n-th roots except 1,
so v_p(R) is the sum of the cluster contributions. Since F_n'=G_n
and leading coefficient 1/n, the standard discriminant-resultant formula
gives disc(F_n)=(-1)^(n(n-1)/2) n p^(-a(n-1)) R. QED (prose).

## Infinite families and finite exceptions

For a>=2, B=H_m, so u and w do not depend on a. In particular
for even a>=2, u=1 and w<=1 imply an odd discriminant valuation:
a-a(n-1) is even, p^a*u is odd, and (p^a-1)w is even.
This works even when n is an odd square, a case for which the 2025
paper's Theorem 5 does not supply a general method.

For m=9, direct rational resultant gives
X=Res(G_9,H_9)=306236856729921117043081411/1626313721561225625600000000
and H_9(1)=7129/2520. Its residues modulo p^2 are:
p=37: X=407, H=589; p=229: X=18778, H=36441;
p=367: X=123312, H=64087. Each X residue is a nonzero multiple of p;
each H residue is a unit. Therefore, for every integer k>=1,
n=9*37^(2k), 9*229^(2k), or 9*367^(2k) has nonsquare discriminant.
The prime checks are elementary trial division up to the square root.
These are three disjoint infinite families of square degrees.

For a=1, the criterion also handles harmonic exceptions to the
paper's mod-p unit test: (m,p)=(3,11),(5,137),(7,11),(9,7129).
The last gives n=64161 without computing the degree-64161 resultant.
These are not claims of priority over all other literature.

## Reproduction and limitations

Run: python3 Yamamura/Research/check_cluster_lift.py
Python 3.13.5, SymPy 1.14.0. Exact rational small resultant vs independent
integer resultant for odd m=1,3,...,11, odd primes m<p<32, a=1,2,3,
mp^a<=100: 32 matches, 4 singular cases, 0 skipped. Also checked seven
explicit certificates above (four a=1, three a=2). The large cases
use the small-resultant criterion, not direct degree-n resultants.
The computation is not formal verification.

Remaining obstruction: when u>=2 (possibly a single deeper zero), or
a>=2 and w>=2, this criterion does not decide the valuation. Also most
square n do not admit m<p with u=1. In particular this is not a full
route to all degrees. Next goal is to formalize the cluster congruence
and the resultant-valuation identity; then extend the lift beyond
valuation 1 by explicit higher-order Taylor expansions. The first
formal obligation is: for p>m, omega^m=1, omega!=1, and p^a-power xi,
v_p(A(omega*xi)-B(omega^(p^a)))>=2. The finite-field inverse-sum lemma is
formally verified in `Yamamura.Research.HarmonicFiniteField`; the cluster
congruence, resultant-valuation identity, and full lift remain unformalized.
Target and active route unchanged.
