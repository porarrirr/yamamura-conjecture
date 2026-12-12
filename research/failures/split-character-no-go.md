# No quadratic rational projector from the split congruence alone

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7648466877).
Target/exploration; no target, result, graph, route or verifier
change. Related to #260, #725, #735, #736 and #740.

## Proposed inference and why it cannot work

Suppose one has reduced possible shared odd primes to a class
of primes congruent to 1 modulo q² (or a larger class containing
it). A tempting strategy is to find a **rational quadratic
character** that is positive at every prime in that class
and negative on one actual prime-power packet. Such a negative
packet character would force odd support outside the possible
shared class. The neutrality condition on the entire split
congruence makes the required negative character impossible.

More generally, for any k≥1 and odd prime q, let
chi be a quadratic Dirichlet character such that

    chi(p)=1 for every sufficiently large prime p≡1 mod q^k
    coprime to its modulus.

Then chi is principal or the Legendre character modulo q
(as a character on the units of its chosen modulus).
Let M be its modulus and g=gcd(M,q^k). Given any unit
u modulo M with u≡1 mod g, solve
p≡u mod M, p≡1 mod q^k by CRT. This is a reduced class
modulo lcm(M,q^k). By Dirichlet's theorem it contains
arbitrarily large primes; hence chi(u)=1. The character
therefore factors through the reduction modulo g. The
kernel of reduction from units modulo q^b to units modulo q
has odd order q^(b−1). Every homomorphism from it to
{±1} is trivial, so the only possible nontrivial character
is the unique quadratic one of F_q^*.

## The actual packets are neutral for both characters

Take n=q^h, h≥1, and A=L_n F_n. Let
W_j=Res(Phi_(q^j),A), 1≤j≤h. These positive integral
norms satisfy the stronger congruence

    W_j ≡ 1 mod q^j.

At q the reduction of A is a nonzero scalar times X^n,
since only the last index has q-adic denominator of full
depth. Thus W_j is a q-unit at the totally ramified
degree prime. For p≠q all places above p in Q(zeta_(q^j))
have residue degree f=ord_(q^j)(p). Therefore the rational
valuation v_p(W_j) is a multiple of f, and each factor
p^v_p(W_j) is 1 modulo q^j. The norm is positive by
conjugate pairing, so multiplying the factors gives
the displayed congruence. This applies to every exponent,
not only the even exponents where the rational discriminant
prefactor is square.

Consequently no such character can give a negative value
on any packet (or packet product) at which the character is
defined as a unit character. Several such characters or
a product of them cannot restore the missing direction.

This does **not** assert that every actual shared odd prime
must split, nor that all split primes are actual contacts.
It only rules out a rational quadratic projector neutral
on the **whole** split class. If arithmetic isolates a
proper subset of actual shared primes, a rational probe might
be neutral on that subset without falling under this lemma.
The Jacobi probes in #735–736 are not neutral on the entire
split class and are not contradicted: a negative character of
the *whole product* is already a full witness.

## Verification and remaining work

The exact replay checks seven small whole packet instances
with the full integer resultants, and displays actual primes
in the 953² split progression where each of the Lucas and
Mersenne probe characters is negative. The latter are
controls on characters, not claims of harmonic contacts.

    python3 Yamamura/Research/check_split_character_no_go.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean checks descent on congruence fibres, odd-order
neutrality and residue-degree multiplicity. CRT and prime
distribution in a fixed progression, the field norm
argument, and exact numerical controls are separate.
Next: constrain the **actual** shared support inside the
split class, relate the harmonic angular values at different
places, or force a negative full-product auxiliary character
as in #735. Do not look for additional quadratic characters
trivial on all of that progression.
