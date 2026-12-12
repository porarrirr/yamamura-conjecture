# The total primitive negative angle need not leave a negative outside collisions

Affected obligation: the actual Q3 rational noncancellation
step in [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
The proposed auxiliary claim was that the true negative
primitive angular product of a Q3 conductor cannot be
fully accounted for by its actual multi-contact or overlap
primes. The claim is false even in the actual constant-one
case, with unit real inverse-common index.

At \(n=25,d=5\), let \(W,J\) be the cleared critical norm
and scalar first jet. Exact \(\gcd(W,J)=31\),
\(v_{31}(W)=2\) and \(\gcd(W,W_{25})=1\).
The two real places of 31 each have primitive depth one.
The unit in their real residue algebra is \(7+25t\), whose
quadratic ideal character at \(31O_F\) is -1. The total
actual angular character is also -1, so the remaining
outside character is +1. The rational discriminant is not
square: the private prime 11 has odd valuation and positive
angle. Thus the example refutes the auxiliary sign
assertion, not the Yamamura conjecture and not the
sufficiency of a negative outside product.

Replay `python3 Yamamura/Research/check_quotient_angular_sign.py`,
which checks the exact characteristic pencil, full relevant
cross modulus, half-degree norm, local square character,
and positive-marker witness. See the
[certificate proof](../strategies/quotient-angular-collision-sign.md).

This failure is for the ordinary exponent one. The
same checker verifies that exponent two has bad sign
+1 and total sign -1, hence leaves an outside witness.
It does not establish that an adaptive exponent
always exists.

## An actual witness silent under every exponent

At the actual strict-Q3 degree
\(n=21883475^2=478886478075625\), the prime 461 has
leading band 23 at depth 5. The exact complete
stationary gcd has the single root 114 of order 5.
Its normalized divided digit is 407 modulo 461,
so the rational discriminant valuation is odd.
Nevertheless the four residues \(1-114^a\),
\(a=1,2,3,4\), are \(348,374,111,94\), with
square roots \(229,36,185,118\).
Every invertible angular exponent (indeed every
nonzero exponent modulo its order) is silent at
this **actual private odd witness**. This does not
show all angular tests fail for this degree; it
disproves the stronger local claim that every
private odd witness is detected by some exponent.

Replay the same branch's
`check_real_angular_reciprocity.py --angular-obstructions`.
It independently checks all stationary roots via
the short harmonic polynomial and a modular power,
then the actual \(461^2\) lift and complete regular
unit. The degree itself is nonsquare.
