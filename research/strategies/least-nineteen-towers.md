# Two fixed square towers with least local witness 19

Refs #1 ([scope 7573846110](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7573846110)), #58/#163/#501/#503/#510/#515. Mathematical research, exploration. #163 gives escapes from finite sets in fixed two-base towers but does not force the next witness; the statement here is exact about the first witness in the displayed families. No universal witness claim.

## Small-coordinate anchor

Let n_0=35²*19^30 (an odd square) and take

    n_u = n_0*361^(3220 u),    u>=0.

At n_0 the strict-Q3 window holds and the leading bands
at p=7,11,13,17 are respectively 1,6,1,7. Their unit
squareclass representatives are 1,3,1,1, which are
squares in the respective residue fields. This uses the
usual normalized band resultant Res(K_m,G_n), with
G_n=(X^n−1)/(X−1). The nonzero residues justify Hensel;
no separability is needed at p=7. At 19, the entire
tower stays in band 3 and has n_u=145 mod 360
because 361=1 mod 360. Thus #515 gives the definite
nonresidue 12 at 19 throughout the tower, including
the ramified prime 19. The earlier #58 3/5-adic
obstruction for odd squares and the full Q3 dyadic norm
as in #510 handle p=2,3,5.

Preserving each of the four smaller-prime bands is
enough: the band-1 rows are automatic, and the other
two have the following verified geometric periods:
```
 (p,m,R)=(11,6,80525), (17,7,288).
```
In the quotient by K_m the pair (X^R,G_R) is (1,0).
Therefore G_n is periodic modulo R, even for repeated
factors. Since 361^3220=1 mod both periods, n_u always
keeps the exact initial degree residues at 11 and 17.
The checker evaluates the initial signs by binary
geometric sums and multiplication determinants.

For the strict dyadic and four smaller odd-prime
windows, use margins B=(10,21,121,17,1480) in the
order p=2,7,11,13,17. The exact inequalities
p L^B<n_0^B and p n_0^B<U^B at each pair (L,U)
certify that the corresponding phases may each vary
in either direction by strictly less than 1/B.
By the #501 grid difference count, **every** prefix
0<=u<=H has at least ceil((H+1)/639315600) terms
for which all five windows recur. For each such term,
19 is the least witness.

## A monomial-only anchor, without a congruence stride

For a denser explicit positive-lower-density subset,
take the intersection (L,U) of these strict windows:
```
 dyadic Q3 with k=1802;
 (7^642, 2*7^642), (11^521, 2*11^521),
 (13^487, 2*13^487), (17^441, 2*17^441);
 (3*19^424, 4*19^424).
```
Set x=floor(sqrt(floor((L+U)/2))) and take the least
s>=x with s=5 mod 360. Put N=s². The checker verifies
N is in the strict intersection; N is a 543-digit
integer, specified here without printing its decimal
expansion. This construction has N=25 mod 360.
For all u>=0, N*361^u stays in band 3 at 19 with
unit representative 14, a nonresidue by #515.
At the lower primes 7,11,13,17 the chosen monomial
bands give square classes independent of n modulo
any auxiliary period. No congruence stride is needed.

The exact margins on the five lower-prime windows
here are B=(21,7,9,11,22) with cell product 320166.
As before, for each finite H at least
ceil((H+1)/320166) values u in 0..H have 19 as
least witness. The exact scan of u=0..5000 sees eight
of these simultaneous-window hits; this is a finite
control, not an estimate of their limiting density.
Neither grid needs any logarithm-independence assumption.

## Verification

`node Yamamura/Research/check_least_nineteen_towers.js`
passed in hosted V8 with exact BigInt window inequalities,
the band determinants and periods, the quadratic trace
recurrence, and the 5001 exponent controls.
Lean/cache/test harness/full verifier NOT RUN.
First formal goal: combine the geometric-period identity
and certified signs with the integer grid counting lemma.
First mathematical gap: select an actual nonsquare prime
for an arbitrary prescribed Q3 degree; these are fixed
families and do not address all exponents in either tower.
