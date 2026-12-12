# Split quadratic collision ledgers and additional fully split primes

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7653943611).
Refs #719 (coupled valuation defects), #801 (short local decisions),
#804 (packetwise reciprocity in prime squares), #807–808 (quadratic
content and probes), #806 (mixed-prime degrees). Target/exploration.
No fixed target, Result, graph, workflow or verifier change.

Two actual compensating orientations occur at the **same pure
prime-power degree**, with both marked local determinants square.
A primitive cyclotomic-unit projection then proves an additional
fully split prime with odd ideal depth in a specified packet.
This does not in general imply odd *rational* valuation at the
additional prime.

## 1. Split quadratic ledgers at singular primes

Let n=q^(2h), q odd prime, A=L_n F_n, p≠q an odd prime split
in k=Q(sqrt(q*)), and d=q^j, 1≤j≤2h. Normalize by p^a F_n with
a=floor(log_p n). Put H=sum_(1≤i≤b) X^i/i with b=floor(n/p^a).
If a=0 retain the constant one; otherwise the reduction is H^(p^a).

For one quadratic embedding the lower half polynomial is
Psi_eta=gcd(Phi_q, sum_(i quadratic residue) X^i - eta),
where eta is one root of T²+T+(1-q*)/4. Then
B=Psi_eta(X^(q^(j-1))) is exactly the selected branch of Phi_d:
lifting a primitive root by the map x → x^(q^(j-1)) preserves
its label. Frobenius permutes this half because p splits in k.
Let G=gcd(B,H) be the squarefree contact factor. With
L=deg B-deg G and c=lc(H), the exact regular unit in F_p is

~~~text
C = (-1)^(L deg H) c^L Res(H/c, (B mod H G)/G).
~~~

The division is exact, and the quotient is B/G modulo H.
The monic resultant product at roots of H proves this formula,
including its leading power when the remainder loses degree.
The Frobenius power of H in the normalized reduction leaves C
unchanged. Evaluate the upper B by composition modulo H G, not
in degree phi(d). For each irreducible factor g of G use its
unramified Teichmüller root, depth d_g and first divided residue
u_g. The exact branch depth is sum deg(g)*d_g and its unit is
C * product N(u_g). This extends the mod-p probe of #808 across
zeros and to every level of the pure-prime tower.

The full regular product uses B=(X^n-1)/(X-1) and the same
quotient rule. On the unit factors of H G (X-1) exponents
repeat modulo p*lcm(p-1,p^f-1), with f the irreducible degrees
of H other than X: the first power fixes residues, and p kills
the nilpotent correction up to multiplicity p. The X factor
if present is simple and disjoint from G. Divided Teichmüller
values use exact binary additive-geometric harmonic moments.
The rational discriminant exponent is V-a(n-1), where V is
the sum of normalized depths; the exact unit includes n.

For two split depth-one contacts and even full valuation,
the first trace Hasse sign is chi_p(-u_1 u_2), and multiplying
the weight by 1-X multiplies it by
chi_p((1-y_1)(1-y_2)). The other blocks are unimodular;
crossing an even nonunit rank with a unit has no Hilbert sign.
A common p-unit scale cannot alter the signs at even valuation.

## 2. Two pure-prime degrees with both orientations

Use n=3^21030 (dyadic index 33331) and n=5^27126 (index 62984).
Both are strictly Q3. At each marked prime the *entire* critical
gcd contains exactly two split depth-one contacts in different
conductors. The normalized discriminant valuation is two in
every row and the following units are squares.

| degree | p | roots (conductors) | unit | quadratic labels | Hasse |
|---|---:|---|---:|---|---|
| 3^21030 | 19 | 7 (3), 17 (9) | 7 | opposite | (+,+) |
| 3^21030 | 109 | 27 (9), 80 (27) | 21 | same | (-,+) |
| 5^27126 | 151 | 19 (5), 86 (25) | 19 | same | (-,-) |
| 5^27126 | 751 | 325 (25), 693 (125) | 451 | opposite | (+,-) |

The second leading digits are (109,4067) and (1448,11012),
respectively. With same labels the direct gap is 2 mod 4 and
the reflected gap is 0; opposite labels reverse this. Both
norms have odd valuation at their marked prime. Therefore
both orientations coexist within the same pure-prime degree,
and in both examples the marked Hasse product is (-,+).
These examples are not counterexamples: p=13 has odd rational
valuation at 3^21030; p=7 has even valuation but nonsquare
unit 3 at 5^27126. A depth-two control at the actual Q3 degree
3^90 has the same two contacts and leading band as the 19 row:
the order-nine contact instead has depth two and divided digit 2,
so the full rational valuation there is **odd**. The replay
checks this digit by a separate literal filtered sum modulo 19³.

## 3. Primitive words force another fully split prime

Let n=q^(2h) be strict Q3, d=q^j, j≥2, K=Q(z) for z of order d.
For b prime to q put U_b(z)=(1-z^b)/(1-z), an integral unit.
At q the actual weight is a unit by the sole last monomial,
so the Hilbert symbol of these two units is trivial. At 2,
with M the maximal dyadic denominator, the normalized second
digit of A is (L_n/M-1)/2+z^(M/2)+z^(-M/2) in the residue field.
It is invariant under inversion. Also the second digit of U_b
is invariant because U_b(z^-1)=z^(1-b) U_b(z), a Teichmüller
multiplier. The Hilbert sign of two units at an unramified
dyadic place is the trace sign of the product of second
digits (proof in #804). All dyadic trace exponents sum over
all primitive roots once and reciprocal pairs cancel. Complex
places contribute +. This extends #804 packetwise to arbitrary
h: for each d and b, the product of chi_P(U_b(z)) to depths
v_P(A(z)) over odd P away from q is +, unconditionally.

Restrict b to g^i mod d for g=1+q, with 0≤i<L=q^(j-1).
Encode the sign bits (weighted by depth parity) as a word
over F_2 in the cyclic quotient modulo X^L-1. Project onto
the quotient by Phi_L(X).

1. If the residue degree f is even, Frobenius contains
   inversion in the cyclic group of units modulo an odd prime
   power. The element z^((1-b)/2) U_b(z) is inversion
   invariant and descends to the index-two residue subfield.
   Here half-exponents are modulo odd d. Subfield elements and
   the correcting odd-order monomial are squares in the whole
   residue field. Hence the entire word is zero.
2. U_(bp)(z)=U_b(z^p) U_p(z), with reduction
   U_p(z)=(1-z)^(p-1), a square. Thus the local word is
   invariant under multiplying b by p. When p^(q-1) is not
   1 modulo d, this power induces a nonzero cyclic shift
   within the q-part. Evaluating at a primitive L-th root,
   its shift scalar is not one, so the evaluation is zero.
   Since L is odd, the primitive quotient is reduced.
3. When q-1 is a power of two (here q=3 or 5), the surviving
   sector is contained in p=1 mod d: an odd-order Frobenius of
   trivial q-part is the identity.

The projected words from all primes sum to zero. If the checked
split primes have a nonzero projected sum, a different fully
split prime has an odd ideal depth in that **same** conductor.
Indeed the outside projected sum must be exactly the checked
word. No assumption that the rational determinant is square
enters this argument.

### Censuses and the actual top packet

At 3^21030 and d=27, the complete census through 1,000,000
checks 4,353 split primes. Its only contact is p=109, y=80,
depth one, word 0x18a, primitive remainder 0x3c. Thus another
p>1,000,000, p=1 mod 27 has an odd contact in this packet.
At 5^27126 and d=125, the census checks 783 split primes.
The sole contact is p=751, y=693, depth one, word 0x6dbec0,
remainder 0xea606. This forces another p>1,000,000, p=1 mod 125.
In the order-nine control at 3^21030, the 19 and 109 words are
identical and the projection really vanishes, so this test
makes no additional-prime claim there.

At n=6561=3^8, take the **top** packet d=n, so complete
splitting itself forces p>n. Testing the 605 split primes
through 45,205,291 gives just one top contact, at the final
prime p=45,205,291, y=25,747,826. Its order is exactly 6561.
The complete critical gcd including *all* lower conductors is
X-y. The divided digit is 32,715,843 at depth one, also checked
by full-degree Horner modulo p². This prime therefore has odd
full rational discriminant valuation. Its primitive remainder
has 753 bits set and SHA-256
9e3e838cf7f3f7d5cd5a59a42efe5bfa9c2da3687328edbcf13586f2ce0e8464
(unsigned big endian). The projection forces another prime
p>45,205,291, p=1 mod 6561, with an odd top ideal valuation.
The extended exact top census runs through **656,100,001**
(100,000 strides), testing 7,757 split primes, and still finds
just the same first contact. Thus the same reasoning raises the
bound on the second prime to p>656,100,001. The rational
valuation at this other prime is not inferred.

## 4. Infinite repeatability and limits

For the first two degrees, all facts in the marked places and
the split censuses persist on infinite subsets of the same
q-power towers. In the finite census preserve b at every prime
and the second band where a root contact occurs. All census
contacts are degree-one at d, so p^a fixes their Teichmüller
roots. At the finitely many marked full local places also keep
n fixed modulo the unit-period moduli from Section 1. Their
q-parts already vanish at the seed; impose an arithmetic
progression in h to preserve the q-coprime parts. The marked
contacts have depth one and are linear. The spare witness at
13 or 7 is preserved in the same way.

The dyadic and p-band windows are open at the anchor because
all these bases differ from q and the Q3 inequalities are
strict. Rotation on the compact closure of the simultaneous
log-phase vector, restricted to the specified progression,
has relatively dense returns to a small anchor neighborhood
(by a finite cover with return translates). Hence the
construction has positive lower frequency in h within that
progression. This does not rely on independence of logarithms,
and does not assert that the forced outside prime varies with h.

Replay:
~~~sh
python3 Yamamura/Research/check_split_quadratic_depth_ledger.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
# Optional extended top census:
python3 Yamamura/Research/check_split_quadratic_depth_ledger.py --top-stride-cap 100000
~~~
Python 3.12.16 / FLINT 0.9.0 / SymPy 1.14.0. The 84 independent
literal root products cover both branches, including singular
and above-degree controls. The censuses use exact gcds and
prime enumeration. Logs only discover or seed integer band
bounds, which the replay compares exactly. Lean checks the
unit cocycle, primitive shift cancellation, exact resultant padding, branch parity,
short binary word certificates, and exact anchor arithmetic.
The local fields, reciprocity, and recurrence steps are written
proofs.

The next obstacle remains excluding compensation of the
guaranteed additional odd ideal valuation by another contact
of the same or a different conductor at that rational prime.
None of the examples settles this at arbitrary prescribed
Q3 odd-square degree.

## Full odd-order primitive projection for arbitrary q

The completely split restriction is not specific to q=3 or 5
if one retains more twists. The unit group modulo q^j is cyclic.
Use a generator of its **entire odd-order subgroup**, of order
L'=q^(j-1) times the odd part of q-1, in place of 1+q.
The even residue-degree sector is still identically zero by
inversion. In the odd residue-degree sector Frobenius itself
belongs to this subgroup; every nonidentity Frobenius induces
a nontrivial shift and is annihilated by projection modulo
Phi_(L'). Thus the same outside-word theorem forces
p=1 mod q^j for every odd q, provided the richer primitive
projection is nonzero. In the two replayed towers and the
degree-6561 example L'=L, so none of the certificates changes.
This uniform restriction does not assert a nonzero primitive
word for any newly prescribed degree or packet.
