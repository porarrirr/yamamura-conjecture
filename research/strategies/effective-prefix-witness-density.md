# Effective finite-box lower counts for actual prefix witnesses

Refs #1 (scope comment 7570337549), #489/#497/#498/#499.
This avoids any assumption about rational independence of
logarithms. It certifies many exponents, not all exponents.

## Finite counting lemma

Given real alpha_1,...,alpha_d and positive integer
B_1,...,B_d, put Q=product B_j. Among 0<=u<=H at least
ceil((H+1)/Q) different u have distance to an integer
strictly <1/B_j for all u alpha_j. To prove this, put
0,alpha,...,H alpha in the product torus grid of Q
half-open cells. Choose a most occupied cell and subtract
the earliest index in it from every index in that cell.
The positive differences (and zero) are all distinct and
satisfy the claim. Unlike a compactness density argument,
this count holds at each finite H and needs no discrepancy
estimate or effective independence theorem.

## Application to a fixed tower

Suppose a square degree n0 is in the strict Q3 window and
in a strict finite-prefix window at an odd prime p. Let
L0 be the semisimple order of #499 for that prefix.
For n=n0 product_i b_i^(2 E_i u_i), choose strides E_i
so n=n0 mod L0. If a prime dividing a base occurs in L0,
it is sufficient that n0 already contain its complete
primary part. Then one applies ordinary multiplicative
orders to the prime-to-all-bases part of L0, and the
saturated part stays zero. Suppose also p does not
divide any b_i.

Choose grids B_2,B_p so the strict windows tolerate a
multiplicative change by at most 2^(d/B_2) in the dyadic
scale and p^(d/B_p) in the p scale, in either direction,
where d is the number of axes. Apply the counting lemma
on each axis separately to
(2 E_i log_2 b_i, 2 E_i log_p b_i).
The sum of the errors over all axes preserves both
windows, after translating their scale exponents.
A rectangle 0<=u_i<=H_i therefore contains at least

    product_i ceil((H_i+1)/(B_2 B_p))

certified parameter vectors. Each retains the actual
local squareclass by #499. For a nonsingular leading
row no second prefix digit is needed: use J=1 and
the same elementary resultant argument.

## Exact 127 result

For n0=127^18, p=11, band 2, take the tower n=127^(2h)
with h=9+2u. Here L0=ord_11(-2)=5, the stride 2
preserves the degree residue 4 mod 5, and the actual
Band-2 unit character is chi_11(3(2^n+1))=-1.
There is no singular stationary root in this row.
Exact integer-power inequalities give B_2=91 and
B_11=14 for the strict Q3 and Band-2 margins.
Consequently **every** prefix 0<=u<=H contains at least
ceil((H+1)/1274) of these simultaneous Q3 nonsquare
certificates. This is an explicit lower density of
1/2548 among all h, not the density of all certificates.
A separate exact scan of u=0,...,5000 gives 189
simultaneous-window hits.

## Real-silent inert examples: both signs have positive lower density

Use the actual p=36847, m=15914 depth-one calculations
of #498 (the two stationary units and the complementary
polynomial results there are inputs, not independently
rerun here). Its Q3 squareclass is square at the template
(a,b)=(130,102) of n=3^(2a)7^(2b), and nonsquare at
(a,b)=(869,36), while the marked inert orbit has even
rational valuation in both cases.

The semisimple period divides R=lcm_(1<=j<=15913)(p^j-1).
LTE gives v_3(R)=2+floor(log_3(15913))=10 and
v_7(R)=2+floor(log_7(15913))=6, noting that the latter
needs even j; the maximum is attained at j=2*7^4.
Both templates saturate these exponents. Thus strides
E_3=ord_(R')(3²), E_7=ord_(R')(7²) are valid with
R'=R/(3^10 7^6). There is no need to materialize R or
compute its huge prime-to-base orders to prove the lower
count. For the first template grids (689,281246503314)
suffice; for the second grids (887,242572734841) suffice.
These use rational window margins and exp(x)<=1+2x
for 0<=x<=1, not rounded floating-point logarithms.
Apply the displayed finite bound with the respective
Q=193778840783346 or 215162015803967 in both axes.
This upgrades existence to positive lower box density
in each specified stride grid (and hence in the full
exponent plane); it does not identify a uniform proportion
over p or over all degree families.

Replay `node Yamamura/Research/check_effective_prefix_density.js`:
exact phase inequalities, 5,001 integer exponent checks,
both actual prefixes, LTE saturation and the quadratic
characters of the supplied residues. Lean, cache, tests
Lean 4.36.0 compiles `Yamamura.Research.EffectivePrefixDensity` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.EffectivePrefixDensity` and `Yamamura.Target`; import/axiom audit clean).
and difference count. The open mathematical task is still
single-degree selection outside all certified windows.

## Lean verification status

`Yamamura.Research.EffectivePrefixDensity` compiles under Lean 4.36 and is kernel-checked: periodic grid hit transport `P c → P (c + kT)` — the finite torus-grid occupancy core, exact `T = 1274` box arithmetic, and replay occupancy counts. Registered as graph node `effective-prefix-density-input`. Pointwise coverage outside every certified prefix remains unformalized.
