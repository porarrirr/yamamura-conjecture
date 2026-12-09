# Moving prime-square conductors: unconditional rank two on recurrent windows

Role: mathematical research, #1 (target/exploration). Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544350290. Reviewed AGENTS.md, STATUS.md, proof graph, literature and main strategy/failure directories (README only on main); PR metadata #69/#73/#151/#202/#235/#238/#239/#245/#246/#250/#251/#253/#255/#256/#260/#262/#264/#266/#268/#276/#277/#283/#284/#288–#291 and the full #253 strategy. The factorwise band-two identity is prior work (#283/#284); recurrence is prior methodology (#14 etc.). The new candidate is full rank for the two simultaneously moving actual conductors on a fixed AP in a relatively dense sequence of multiplicative windows, without GRH. No claim of exhaustive PR diff review or of pointwise completeness.

## Theorem (unconditional paper proof)

Let q be prime, n=q², L=lcm(1,...,n), A=L F_n, R_d=Res(Phi_d,A), d=q,q². Define a good integer j>=0 by existence of nonnegative integers a,b satisfying
    99*2^j <= 100*73^a <= 101*2^j,
    99*2^j <= 100*79^b <= 101*2^j.
For EVERY prime q=113 mod 936 in
    113*2^(j/2) <= q <= 119*2^(j/2)
for a good j, n is in the hard third quarter and the two actual norm classes [R_q],[R_q²] are linearly independent over F_2 in Q*/Q*². Consequently disc(F_n) is nonsquare. This family has positive lower relative natural density among prime roots (hence also among hard-quarter prime roots), and is infinite above every finite certificate bound.

### Proof of the actual factorwise unit bridge
For p>=5, p!=q, and 2p^e<=n<3p^e, p^e is the largest p-power at most n. Write u=L/p^e, a p-adic unit. Reducing A mod p leaves u*(X^(p^e)+X^(2p^e)/2). The p^e-th power map permutes primitive d-th roots in the algebraic closure of F_p, since p∤d. The product of these roots is 1 for d=q,q², and their number phi(d) is even. Hence
    R_d = (u/2)^phi(d) Phi_d(-2) mod p.
When the cyclotomic value is nonzero, its quadratic symbol is exactly the unit character of the ACTUAL R_d. In particular put X=2^q+1 and Y=2^(q²)+1; the two characters are those of X/3 and Y/X, respectively, provided X,Y are units. This is a reduction modulo p, not a global squareclass identification with auxiliary cyclotomic values.

### Two independent rows
The interval gives 12288*2^j < n < 14336*2^j, with dyadic base 8192*2^j. Put t73=73^(2+a), t79=79^(2+b). For p=73,79 the good-index inequalities give 2t_p <= n < 3t_p: indeed 2*101*p² < 100*113² and 100*119² < 3*99*p². Thus both leading digits are two. Since q=113 mod lcm(72,78)=936, exponent reduction gives the following exact residue rows, independent of j:
    p    X    Y    X/3   Y/X    signs
    73   33   56   11    57     (-,+)
    79    6   46    2    34     (+,-)
The signs follow by Euler's criterion; all entries are nonzero. If R_q^i R_q²^h were a rational square for i,h in {0,1}, the first row forces i=0 and the second forces h=0. Thus the rank is exactly two. For square n the discriminant equals n L^(1-n) R_q R_q² (positive sign), with square prefactor, proving nonsquareness. No valuation of either norm at the detector primes is odd: these are unit-character witnesses, which force nonzero global parity vectors, not necessarily private valuations at 73 or 79 themselves.

### Infinitude and positive lower relative natural density
Let alpha=(log 2/log 73, log 2/log 79) in the compact torus T². The closure H of the integer orbit of alpha is a compact subgroup. The forward orbit is dense in H: compactness gives arbitrarily late returns to 0 (or exact periodicity), so negative iterates lie in its closure. Fix the open neighborhood U of 0 in H given by both torus distances <1/1000. Since log 79<5, a return j alpha in U implies the displayed good-index bounds by exp(±0.005) in (0.99,1.01), with a,b nonnegative for j>=0. The sets -r alpha+U, r>=0, cover H by density, and a finite subcover has largest index M. Thus every [J,J+M] for integer J>=0 contains a good j. This does not assume rational independence of logarithms.

For each such j, put T=2^(j/2). The prime number theorem in the fixed reduced progression 113 mod 936 (gcd=1, phi(936)=288) gives
    # {q prime : 113T<=q<=119T, q=113 mod 936}
      ~ 6T/(288 log T)
as T tends to infinity. To see the lower natural density claim, for X large set J=floor(2 log_2(X/119)). There exists a good j in [J-M,J], so 119T<=X and T>=X*2^(-(M+1)/2)/119. By PNT and the preceding count the liminf, normalized by pi(X), is at least
    (6/(119*288))*2^(-(M+1)/2)>0.
No effective numerical bound for M is asserted. This covers unbounded prime-square degrees, not merely a finite extension. As an exact nonzero return, j=13011,a=2102,b=2064 satisfies both good-index bounds (the checker verifies large integer inequalities); existence of primes in that specific finite window is not claimed or needed.

## Scope, relation to prior work, and remaining gap

Unlike #284's fixed collection/low-conductor transfer, the two indices here grow with q, and the larger index equals n. Both actual factors are simultaneously independent with no GRH or small-conductor condition. Unlike a single #151 witness, the two rows certify every nonempty subproduct. This uses the already known factorwise bridge, not a new bridge; the individual degree witnesses are implicitly within the existing band-two criterion. No claim of new coverage outside all earlier pointwise criteria, or improvement over #228's exceptional count. The theorem provides an explicit infinite subfamily ruled out for the two-factor cancellation problem and a stronger rank statement than mere nonsquareness on that subfamily. It does not eliminate every possible exception. Fixed detector sets cannot cover all prime squares (prior local obstruction); recurrence only constructs favorable windows, not a witness for arbitrary q.

#69/#253 already exclude nonlifting upper support p^(q-1)≠1 mod q², while #255/#256/#73 obstruct inferring parity independence from support alone. Neither the recurrence nor the local unit rows prove the nonexistence of global parity cancellation outside these windows. The approximately 5.346 GRH constant gap in #283 remains for a pointwise argument; it is bypassed only for this family, not closed.

## Verification and handoff
Standalone checker Python 3.13.5 / SymPy 1.14.0: PASS, exact two rows, interval endpoints, nonzero j=13011 return, 224 independent finite-field resultants for odd prime q<32 (7.15 s, 131792 KiB). The checker constructs p^e F_n coefficientwise; its norm differs from R_d by an even power of the p-unit u, as in the proof. Lean 4.36.0 now contains `Yamamura.Research.PrimeSquareRankTwoWindows`: kernel-reduced detector residue rows and mixed-sign Euler certificates, endpoint inequalities, hard-quarter window endpoints, the exact nonzero recurrent index `j=13011` inequalities, and progression modulus data. The factorwise band-two resultant identity, compact recurrence argument, fixed-progression PNT density proof, and finite-field resultant bridge remain unformalized. Local verification: PASS exact Python/SymPy replay (diagonal character rows, all window inequalities, exact `j=13011` return, 224 independent small finite-field resultants); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). Draft per AGENTS.md. First formal goal: factorwise band-two resultant identity and the two exact Euler rows, then compact recurrence and fixed-AP PNT. First remaining mathematical goal: cover prime q outside recurrent rank-two windows by a genuinely pointwise witness (or force a nonlifting odd valuation of R_q). Next:
    python3 Yamamura/Research/check_prime_square_rank_windows.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target, Result, graph, route, workflow or verifier changes, no formal/linked promotion.

## Lean window input

`Yamamura.Research.WindowHardQuarterInput` kernel-checks the sliding-window implication: a moving prime in `[113·2^k, 119·2^k]` has its square in the hard third dyadic quarter `3·2^(2k+12) ≤ 2q²`, `4q² < 7·2^(2k+13)`, together with the exact endpoint dyadic constants. The factorwise band-two resultant identity, Euler rows, compact recurrence, and fixed-AP PNT remain unformalized.
