# Local square-class witnesses via compressed resultants

Refs #1. This is a partial result, not a proof of the conjecture.
It uses the discriminant reduction and resultant identity of
[Cullinan–Gajek-Leonard (2025), §1](https://math.colgate.edu/~integers/z39/z39.pdf).
Their Theorem 5 uses p-adic valuation when n=mp; this test also uses
the quadratic character of a unit, including at primes not dividing n.

Let p be an odd prime, q=p^e the largest p-power at most n, and n=p^a d
with p not dividing d. Write G_d=1+X+…+X^(d−1), and set
H=1+Σ_{i=1}^n X^i/i if e=0, and H=Σ_{i=1}^{⌊n/q⌋} X^i/i otherwise,
in F_p[X]. The denominators here are all nonzero modulo p.

Over Z_(p), A=q F_n has integral coefficients, and over F_p its image is
H^q: for e>0 exactly the powers with k=qi survive, with coefficient 1/i;
for e=0 this is reduction of the original polynomial. Also
G_n=(X−1)^(p^a−1) G_d^(p^a) in F_p[X], by Frobenius applied to X^n−1
and cancellation in the polynomial ring. Thus the p-integral resultant
R=Res(G_n,A) has residue
H(1)^((p^a−1)q) Res(G_d,H)^(p^a q).
In F_p this is Res(G_d,H) unless a>0 and H(1)=0, in which case it is
zero. The exponent-zero case gives factor 1 even if H(1)=0.
When this residue r is nonzero, v_p(R)=0. From F_n'=G_n and leading
coefficient 1/n, disc(F_n)=(-1)^(n(n−1)/2) n q^(−(n−1)) R.
For odd n, q^(n−1) is a square, so either odd a or a nonresidue
(-1)^((n−1)/2) d r modulo p proves non-squareness. A zero resultant
gives no conclusion; the checker does not infer nonsquareness from it.

The computation uses repeated squaring of (X^d,G_d) modulo H, then a
Euclidean resultant. If B=G_d mod H and B is nonzero,
Res(G_d,H)=(-1)^((d−1)deg H) lc(H)^(d−1−deg B) Res(H,B).
For B=0 the resultant is zero, and G_1 is the unit case. This avoids
the cost of a degree-d computation when p is small. Independent checks
compute the determinant of multiplication by A in F_p[X]/(G_n) directly,
using X^n=1 and X^(n−1)=−(1+…+X^(n−2)), valid even for repeated roots.

Executable (Node):
```sh
node Yamamura/Research/discriminant_local_witness.js 10001 2039
```
V8 exact integer arithmetic (all Number intermediates below the safe
integer limit): all 2,500 degrees n=5,9,…,10001 have a witness, including
all 49 square degrees in that range. Largest witness prime 73; 2,499
witnesses have p≤n. 705 independently computed determinants at
2≤n≤48 and odd p<55 matched the reduced resultant, including singular
controls. Output includes (n,p,a,unit) for each degree. This finite
result gives corresponding instances using the published alternating-group
containment, not a Lean proof of the conjecture. The Lean 4.36 module
`Yamamura.Research.DiscriminantLocalWitness` now kernel-checks the
characteristic-`p` geometric factorization, the compressed
Frobenius-resultant identity, the odd-valuation nonsquare obstruction, and
the residue nonsquare obstruction for integer-valued tests.

Next: connect the `p`-integral resultant and discriminant formula to these
finite-field identities, package the full local unit criterion for the
actual rational polynomials, and identify families of n for which a
uniformly bounded set of primes suffices, or prove a precise obstruction to
such a bound. A finite search alone supplies no such bound.
