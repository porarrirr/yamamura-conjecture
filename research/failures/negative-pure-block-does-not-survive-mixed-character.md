# A negative pure-conductor block need not survive mixed factors at the same prime

Refs #1 (target), #234/#255/#256/#283/#306; companion research/strategies/composite-cyclic-spectral-blocks.md.

Refuted auxiliary claim: in a nonsingular second-band actual norm character row, a negative pure prime-power block necessarily implies negative total character, even when the degree is an odd composite-root hard-quarter square.

Take p=2731, e=3, n=(3*75703)^2=51578497881, r=ord_p(-2)=13, g=2. Both 3 and 75703 are primes; n lies in the strict hard quarter at k=35 and 2p^3<=n<3p^3. For (i,j)=(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2) the actual R_(3^i*75703^j) character bits are 10111101. The pure 75703 block is negative, but its complement is also negative, and the total character is positive. All norms are p-units (13 does not divide n), so this is an actual local square at p, by the modular band bridge in #306. It is not a counterexample to global nonsquareness, nor to the forward inflation results #291–293. In particular the fixed-n block factors here are not silently identified with those of a smaller degree.

Replay node Yamamura/Research/check_composite_cyclic_spectral_blocks.js. Hosted exact checker passed 71248 difference products, 7232 rectangle checks and two actual-character rows. No full integer resultant computed; Lean/project verifier not run. The example rules out reverse induction from a negative pure block alone; any such induction needs additional arithmetic on the mixed complement or another prime.
