## Obstruction to pointwise even-exponent third-band witnesses

Refs #1 (target/exploration), #151/#174/#202; see `research/strategies/square-root-offset-even-bands.md`.

Refuted auxiliary claim: every hard-quarter odd square n has an odd prime p and integer j>=1 with 3p^(2j)<=n<4p^(2j) and negative normalized third-band unit character.

Take n=1681=41². Its dyadic scale is 1024, and 1536<=1681<1792, so it lies in the unresolved third quarter. The integer candidates Q with 3Q²<=1681<4Q² are exactly 21,22,23. The first two are not prime powers; the only possibility is p=23,j=1. Here h=5 and the formula of the strategy gives unit character +1, not zero. Thus the discriminant is locally square at the only eligible even-exponent third-band prime. This is not a target counterexample: p=563 lies in band two with e=1 and (3(2^1681+1)/563)=-1, proving nonsquareness via #151. Direct Python Euler checks and exact interval enumeration are in `Yamamura/Research/check_square_root_offset.py`.

The unrestricted union of even and odd bands, and singular valuations, remain open. Fixed-offset Dirichlet density cannot resolve the moving prime-power constraint for a prescribed s; do not infer pointwise coverage from it.
