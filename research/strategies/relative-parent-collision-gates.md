# Two exact parent-algebra gates for the entire collision support

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7651620526), following #697 (scalar collision content), #755/#762 (relative jets), #774 (corank), and #779 (fixed support with distinct local signs). This is an exact reduction, not an impossibility theorem for strict-Q3 signs.

## Construction without the enormous full W and J

Let n=q² with odd prime q, A=L_nF_n, and fix the embeddings
with y=x^q from the upper conductor-q² algebra to the
parent conductor-q algebra E=Q[y]/Phi_q. In E put
```
L=A(y),   U+T V=N_rel(A(x)+T) mod T²,
C=L U,   D=U+L V .
```
Take integral representatives in Z[y]/Phi_q. The complete
critical resultant pencil, after dropping all powers T²
and higher, is the norm of C+T D to Q. Let S be the
**next-to-last Smith invariant** of the multiplication
matrix M_C in the parent integral cyclic power basis.
Let I be the positive lattice index of the ideal generated
by C and D in the same order; compute it by the HNF of
the stacked row multiplication matrices M_C and M_D.
Then the set of prime divisors of gcd(W,J) in the original
degree-n critical pencil is **exactly the support of S I**.
One can compute these two support gates without first
forming the full scalar norm and full derivative.

Here is why. For p≠q the parent algebra is étale, so it
splits into the q−1 geometric parent coordinates over an
algebraic closure of F_p. Write c_i,d_i for the two
coordinates. If all c_i are nonzero the norm is a unit.
If at least two c_i vanish the constant term and the
entire first derivative vanish. This is exactly
rank(M_C mod p)≤q−3, detected by S. If precisely one
c_i vanishes, the derivative equals d_i times a product
of nonzero constants, hence vanishes exactly when
d_i=0 there. The ideal (C,D) fails to generate the
residue algebra exactly when such a common geometric
zero exists, detected by I. These cases give the exact
support union even if both gates trigger at one prime.
At p=q, A modulo q is a unit monomial after scaling
by L_n/q²; both parent values and the original critical
product are units, so q belongs to neither side.
There is no p-adic depth-separation assumption.

Interpretation: the Smith condition detects collisions
between different parent coordinates; the ideal condition
detects a collision retained inside a parent coordinate,
which a test of just the relative norm value could lose.
The second mechanism can occur even when the parent
critical gcd has degree one. These are tests on complete
rational prime support, not descriptions of its exponent
or local squareclass. To recover those data, use the
local lift or Hasse formulas at the surviving primes.

If lower/upper scalar norms are independently proved
coprime, the upper-only version (drop L, take C=U,D=V)
and the corresponding lower test detect all collisions
without cross terms. This is an optional further
reduction, not an assumed coprimality theorem.

## Exact controls and replay

At actual n=9,25,49,121, the two gates agree with all
complete scalar collision contents independently computed
from the original uncompressed multiplication pencil.
At 25 the prime 31 is detected by the Smith gate alone.
At the old derivative-preserving n25 controls of #779,
the two gates distinguish two genuinely different ways
to obtain the same rational collision prime p=151:
shift residue 22656 mod151² has contacts in different
parents; shift residue 22737 mod151² has both in the
same parent. The p251 rows give additional vertical-only
controls. These remain deformation examples.

Replay `python3 Yamamura/Research/check_relative_parent_gates.py`
with python-flint and `python3 scripts/verify.py`. A trusted
relative-jet binary checkpoint can be replayed by appending
`q /path/to/relative-q-squared.bin`; it uses the exact staged
format (little-endian length-prefixed signed integers), and
the options --horizontal-only and --vertical-only isolate
resource costs. The Lean module checks the two parent
product-derivative cases. The étale and Smith/Hermite
support identifications are written proofs. This rearranges
the expensive arithmetic; it does not promise that very
large parent matrices fit in memory, or determine the two
global Hasse products.
