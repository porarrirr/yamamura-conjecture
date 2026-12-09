# Two harmonic moments and a new deep ramified family

Refs #1 (target, exploration), #40, #80, #100, #105.
Primary role: mathematical research; the first harmonic moment cancellation is Lean verified, while second moments/valuation comparison are not. No target, graph or route changes.

## New family

For every odd a>=3, the degree n=57575*11^a has nonsquare
discriminant, witnessed at p=11. In these cases the older valuation
cutoff of #40 does not apply. This adds a family by applying the
second-layer argument of #105, not a first proof of that argument.
The integer 57575 is not a square; the square-multiplier portion
of the search below did not produce a deep example.

## Fast second-layer test at split tame roots

Use the notation of #105: p odd, p not dividing m, h=floor(log_p m),
B(X)=p^h H_m(X), A=p^(h+a)F_(m p^a), and a>=2. For a nonidentity
m-th root t in Q_p (a Teichmuller lift in this computation), set
L_j(t)=sum_(r=1)^(p−1) t^r/r^j, S_j(t)=sum_(b=0)^(m−1) b^j t^b.
The correction defined in #105 satisfies
\[
 T_t(t)\equiv -S_1(t)L_2(t)+pS_2(t)L_3(t)\pmod {p^2}.
\]
Indeed, use (bp+r)^(-1)=r^(-1)−bp/r²+b²p²/r³ modulo p³ in
its block sum, then divide by p. The zero-th moment S_0 vanishes.
Multiplying each finite sum by 1−t and shifting gives
\[
 S_1=-m/(1-t),\qquad S_2=-m^2/(1-t)-2mt/(1-t)^2.
\]
Thus the second correction mod p² costs only p−1 summands,
independently of m. This replaces the long mp-index sum at each
selected m; the initial tame H_m still requires evaluation.
The derivative check from #105 gives tT_t'(t)=m L_1(t)/(1−t) mod p.

For completeness, in the ramified fiber at t, write z=t xi and
u=z^(p^(a-1)); since the split t is Frobenius fixed and t^m=1,
u^p=t and u reduces to t. The top harmonic layer is exactly B(t).
The next correction is p^(h+2)T_t(u). Every deeper layer k>=2
has valuation at least h+2k: the index decomposition groups
j=b p^k+r, and the sum of t^b/(b p^k+r) vanishes modulo p^k
because sum_b t^b=0. This establishes that computing T_t(t)
mod p determines whether the whole fiber has valuation h+2,
provided the corrected digit is nonzero.

## Exact data for the new family

For m=57575, p=11, h=4, the leading band digit is 3.
The reduction of B is a Frobenius power of H_3, and
H_3(X)=X(X−1)(X−3)/3 in F_11[X]. The root 0 is not a
root of unity, 3 has order 5 (which divides 57575), and
p does not divide m, so the only singular nonidentity tame
root, including in nonsplit factors, is the lift t of 3.
All other nonidentity fibers are units. Computation gives
\[
 v_{11}(B(1))=1,\qquad
 B(t)/11^6=32\bmod121,\qquad T_t(t)=30\bmod121.
\]
Their sum is 62 modulo 121 and nonzero modulo 11. For odd a>=3
the extra constant p^(h+a) cannot affect this digit. Every root
in this singular fiber has valuation 6. The identity fiber has
valuation 1, by the elementary vanishing of the first correction
sum modulo 11 (pair r and p−r), so its contribution after omitting
the root 1 is 11^a−1. Since n=1 mod4 for odd a, the exact result is
\[
 v_{11}(\operatorname{disc}F_n)
 =a-(a+4)(n-1)+6\cdot11^a+(11^a-1),
\]
which is odd. This gives the claimed infinite family using the
published Galois reduction cited in the repository literature.
The even-a degrees are already 3 mod4; no claim for a=1 here.

## Independent checks and search limits

Replay: node Yamamura/Research/deep_ramified_square_seeds.js
or add --scan for the exhaustive search within the stated limits.

Hosted V8 exact BigInt checks, with direct coefficient sums and
independent closed-moment evaluations for m=85,475,57575 at 11.
The first two reproduce #105's decisive digits (101 mod121 is
2 mod11, and 22 mod121 is 2 times 11); the latter's derivative is
1 modulo 11, also agreeing with #105. Exhaustively scanned odd
m<=250000 coprime to p for p in {7,11,13,19,23,29,31},
all nonidentity split tame roots whose order divides m,
requiring v_p(B(t))>=h+2 and v_p(B(1))<=h+1.
Four hits: (11,85), (11,475), (11,57575), (13,7443); the 13-adic
one is already solved by the sign because its degrees are 3 mod4.
None had square m. This is neither a nonsplit search nor a
negative result beyond the stated depth, identity and size filters.

Standalone Node, Lean, cache, standard tests, verifier not run.
First formal task: denominator expansion and moment recurrences in
the valuation ring, then the root-fiber valuation argument.
Next: lake exe cache get; python3 -m unittest discover -s tests;
python3 scripts/verify.py.
