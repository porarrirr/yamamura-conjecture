# Rational-root probes detect exactly the above-degree odd-valuation obstruction

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7647792973).
Target/exploration, following #730, #734, #735. No target, route,
graph or verifier edits. In the actual arithmetic, W denotes the
positive cleared resultant; the discriminant prefactor is a rational
square at the odd square degrees under study.

## General exact equivalence and its limit

Let q be an odd prime, n any integer at least q², and W a
positive integer. Let C be 8 lcm(1,...,n). The following are equivalent:

1. Some rational prime p>n has v_p(W) odd.
2. There is a positive r divisible by C such that gcd(W,Phi_q(r))=1
   and (W/Phi_q(r))=−1 as a Jacobi symbol.

The reverse implication is immediate from multiplicativity:
Phi_q(r)≡1 modulo every prime ≤n, and ≡1 modulo 8.
Thus all small prime contributions, including 2, are +1
(by reciprocity for odd primes), and any negative symbol needs
an odd valuation above the desired threshold.

For the converse take an odd-valuation prime p>n≥q². Over F_p,
Phi_q is squarefree of degree q−1, because X^q−1 is separable.
[Weil's character-sum bound](https://pmc.ncbi.nlm.nih.gov/articles/PMC1079093/)
for the quadratic character is (q−2)sqrt(p). This is strictly
smaller than p−(q−1) since sqrt(p)>q. If every nonzero value
of Phi_q were a square, the sum would be at least p−(q−1), a
contradiction. Choose a residue r_p at which the value is a
nonsquare. Use CRT to impose r≡r_p mod p and r≡0 both modulo C
and modulo every other prime dividing W. Then B=Phi_q(r) is
coprime to W and B≡1 mod8. Reciprocity leaves just the chosen
negative sign at p; this proves the equivalence.

In particular this criterion applies to the cleared resultant at
**every odd square degree** n>1: choose any prime q dividing its
square root, so q²≤n. Only the explicit cyclotomic two-packet
evaluator below assumes n=q². For other n the integer resultant can
still be reduced modulo N. A useful exact decomposition over the
composite ring is given below; selecting a uniformly useful
auxiliary modulus remains separate.

The statement is a factorization-free **verification criterion**,
not a constructive proof of its own hypothesis. The forward CRT
uses the hidden prime and the other prime divisors of W; its r can
be enormous. In particular the small coprime r=2 and the Lucas
probe at 113² both give positive *full* characters, though this
degree is not a square and r=5 is negative. No uniform bound for
finding a useful small r is claimed.

## Rational coordinate and denominator primes

For a small candidate integer r>1, assume r≠1 mod q. Put
N=Phi_q(r)=(r^q−1)/(r−1). The geometric sum gives r^q=1 modulo N,
and gcd(N,r−1)=gcd(q,r−1)=1. Thus every rational prime dividing N
splits fully at q, without factoring N, and r is an exact order-q
coordinate even modulo each prime power. The real element
(r−z)(r−z^-1) has precisely this auxiliary norm, since the
pair of inverse roots in each real place gives the full q
cyclotomic product.

To evaluate both harmonic packet norms modulo N, the rational
polynomial F may have nonunit denominators at p|N with p≤q².
The split residue class means one can enumerate exactly this
small subset, remove its full prime powers p^a from N, and
leave the remaining (unfactored) V. On V use the ordinary
coefficient 1/j. On p^a use the coefficient p^E/j where p^E
is the largest p-power ≤q²: divide out the p-part of j over
the integers and invert only the remaining unit modulo p^a.
Combine these congruences by CRT; the constant coefficient
is similarly 1 or p^E. The exact replay independently compares
each small prime's resulting polynomial modulo p against its
short harmonic leading term.

This normalization preserves the scalar packet Jacobi symbols:
relative to the L-cleared integer polynomial the ratio at a
local auxiliary prime is a unit, and on an entire cyclotomic
packet its norm is an even power (both conductors are odd).
When both local harmonic packet norms are units, the quotient
character therefore agrees with the true cleared packet character.
This unit premise is verified by exact gcd of the two modular norm
values against N; a nonunit is a failed probe for this protocol,
not a nonsquare conclusion. The upper relative row uses the
division-free cyclic product of #735; a separately reduced
binomial orbit checks the modular row value at the auxiliary root.


For a general odd square n divisible by q, split the whole critical
resultant modulo N by

    (X^n−1)/(X−1) = ((X^(n/q)−1)/(X−1))
                      * product_{1<=i<q} (X^(n/q)−r^i).

The distinct auxiliary roots differ by units (reduce at each p|N,
where they have order q), so this is also a decomposition of
the finite quotient ring. Multiplicativity of the monic resultant
gives an exact smaller-factor computation **including every
conductor**, not an inference that individual packet signs cannot
cancel. A direct control at n=225, q=5, r=3 modulo 11² compares the
complete integer resultant to the product of these five smaller
ones, with the correct normalized harmonic polynomial. The
prime-square orbit algorithm below is a further optimization,
not needed for this identity.

## 113² controls and their mathematical meaning

At r=2 the small normalized denominator prime is 3391. At r=5
they are 2939 and 6329. The two unit coprime tests, precise
short-row normalizations and independently computed binomial
norms pass. After removing the two full lower depth-one anchors
227 and 8878411 as in #734 (no upper contribution), the exact
rational packet rows are

    r=2   (−1,−1)
    r=5   (+1,−1).

These are independent rows over F2. In the two signed below-degree
screens (394 and 407 eligible gcds) the only odd residue-degree
contact before removals is the known 227 in the first row.
Consequently the two residual rows occur on at least two distinct
above-degree rational prime columns, since one column can span
at most one dimension. The second row alone has negative full
character and therefore yields an additional full odd valuation.
These are independent reproductions at an already settled degree,
not a claim of primes distinct from #730's existential witnesses.


## Independent rational rank two at 953²

The rational probe r=2, N=2^953−1, gives the **opposite actual
packet row** to #735's Lucas probe:

    Lucas probe of #735   (−1,+1)
    Rational root r=2    (+1,−1).

For r=2 the only denominator prime is 343081, of norm exponent
one. Its CRT normalization and the full unit content test pass.
There are 19,013 eligible below-degree primes with (p/N)=−1
and nontrivial leading band. The only potential odd residue-degree
contact is the known 1907 pair, which has exact depths one and one
and lies wholly in the lower packet (replay at immutable #735
head beaacdc2220c96c0b692b5c0016f907e5b6008d7). It therefore does
not contribute to either scalar packet parity. The other rational
probe's below-degree screen in #735 has no odd residue-degree
contacts at all. Both scalar rows are thus supported above n.

Consequently at least **two distinct rational primes above 953²**
have odd valuation in at least one packet, and each packet
has odd valuation at some such prime. The Mersenne full Jacobi
product is independently negative, giving a full odd witness
above degree without using the Lucas modulus. The two proofs
might still select the same *full-discriminant* odd prime; rank
two is a distinction for packet support, not a claim of distinct
full odd valuations. In particular one of the additional rational
primes might be shared odd. This result is independent of the
geometric split-prime matrix in #735.

The full r=2 replay used 250.17 seconds and 5,120,868 KiB peak
RSS; the separate binomial check completed at 248.59 seconds.

## Verification and remaining obstruction

Python 3.12 / FLINT 0.9 / SymPy 1.14. Replay

    python3 Yamamura/Research/check_rational_root_probe.py --q 113 --r 2 5
    python3 Yamamura/Research/check_rational_root_probe.py --q 953 --r 2
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean checks the cyclotomic power identity at the auxiliary
modulus, the neutral value at a small prime, and the strict
inequality used with Weil. Weil, CRT, the number-field linkage and
large arithmetic are written proof and exact Python, not formal
claims. The remaining obligation for a prescribed q is to prove
the existence of a useful small probe or find a different way
to force an odd full valuation; the completeness direction alone
does not settle pointwise existence.
