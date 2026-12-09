# Actual Smith odd-layer compression by invariant-factor pairing

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550111259), #202/#248/#283/#354/#368/#372/#373/#378/#384/#387/#388/#391/#392/#396/#397/#400. Primary role: mathematical research. #397 supplies the exact tensor/max-cut energy E_B and its mod-4 congruence, #373 the actual Smith profiles, #396 the candidate exact local tame/wild formula. The delta is an exact integral, factorization-free attainment of the odd-layer lower bound, an exponent bound and a fourth-power quotient from the prior energy, with strict actual controls. It is not a universal prime-selection theorem. PR metadata through #400, selected full strategy patches (#248/#283/#396/#397), main AGENTS/STATUS/literature/failures README/graph reviewed; not all Lean patches audited.

## 1. Construct the smaller integer from the actual harmonic quotients

Fix odd n>1, L=lcm(1,...,n), A=L(1+sum_(k=1)^n X^k/k), and B a nonempty subset of the conductors d>1 dividing n. Let C_d=Z[X]/(Phi_d,A), R_d=|C_d|=Res(Phi_d,A)>0. The equality follows from the determinant of multiplication by A on the free cyclotomic ring. The determinant is nonzero: at an nth root z != 1,
    F_n(z)=1+integral_0^1 (1-u^n) z/(1-uz) du
and Re(z/(1-uz)) >= -1/(1+u), so Re F_n(z) >= 1-log 2 >0. Complex conjugate pairing gives positivity. (These nonvanishing and norm facts are already in prior work.)

Let C_B=direct sum_(d in B) C_d. Use Smith normal form of the block diagonal matrix of actual multiplication maps. Write invariant factors 1<=a_1|a_2|...|a_t, including unit factors, and prepend a unit if necessary to make t even. Define
    J_B=product_(i=1,...,t/2) (a_(2i)/a_(2i-1)).
Each quotient is a positive integer. There is no need to factor any R_d or enumerate cuts.

**Theorem.** J_B divides a_t=exp(C_B) and
    product_(d in B) R_d = J_B * (product_i a_(2i-1))^2.
For every rational prime p,
    v_p(J_B)=o_B(p)=#{j>=1 : sum_(d in B)b_d(j) is odd},
where b_d(j)=dim_Fp(p^(j-1) C_d/p^j C_d).
In particular J_B is a positive integer in the actual product squareclass. With E_B the exact common-zero tensor/max-cut compression in #397,
    J_B | E_B,     E_B/J_B is an integer fourth power.
All statements include ramification, without a local precision cap.

Proof: Write x_i=v_p(a_i), nondecreasing. The total Smith layer rank at height j is the number of i with x_i>=j. Since t is even, its odd values occur on the disjoint integer intervals x_(2i-1)<j<=x_(2i), including empty intervals. Their total length is sum_i(x_(2i)-x_(2i-1)), precisely v_p(J_B), and at most x_t. This proves divisibility by the exponent, at every prime. The product identity follows by multiplying the pairs. For any conductor cut S, let z_j=sum_(d in S)b_d(j)-sum_(d notin S)b_d(j). Its parity is the total layer parity. Hence z_j²>= (total layer parity) and z_j² is congruent to that parity mod 4. Expanding the actual tensor lengths as in #397 gives v_p(E_B)=min_S sum_j z_j². Every candidate value is at least o_B(p) and congruent to it mod 4, so its minimum has both properties. Therefore the positive integer quotient is a fourth power. QED.

The stronger conclusion is not that J_B is squarefree: odd layers can occur at two or more heights. The parity information is exactly preserved, not improved by assuming independent primes.

## 2. Factorization-free construction and block recursion

One can obtain the a_i by computing the Smith factors of the smaller actual conductor multiplication matrices individually, concatenating them, padding by 1, and applying the usual adjacent insertion-sort network with comparator (u,v) -> (gcd(u,v),lcm(u,v)). At each p this comparator independently sorts the pair of valuations; after the full network every p valuation sequence is nondecreasing. The product of cyclic p-primary groups is unchanged at each comparator, hence the resulting divisibility chain is exactly the invariant factor chain of the actual direct sum. This avoids a giant block-diagonal Smith computation, integer factorization and the exponential cut enumeration. No claim of polynomial bit complexity for the full harmonic matrices is made.

For any partition B=disjoint union B_i, at each height the total layer parity is the XOR of the block parities. Its integer indicator is at most their sum, congruent to their sum mod 2. Summing shows J_B divides product_i J_(B_i), with integer square quotient. This is the direct odd-layer version of #397's block recursion. In addition J_B divides lcm_(d in B) exp(C_d), since the latter is exp(C_B). Thus the full representative is bounded by a single annihilator, regardless of the number of conductors.

## 3. Connection to the local witness selection obligation

For n=s² odd, disc(F_n)=n*Res(G_n,F_n) (n=1 mod 4), where G_n=(X^n-1)/(X-1). Since n and L^(n-1) are squares, [disc F_n]=[product_d R_d]=[J_D], D={d>1:d|n}. In fact the rational quotient is the explicit square (s*product_i a_(2i-1)/L^((n-1)/2))². At every odd p, the valuation parity and normalized-unit quadratic character of J_D equal those of the true discriminant. Consequently any non-square J_D forces an odd-valuation prime divisor of J_D, and that prime divides exp(C_D). Conversely J_D square is exactly the original unresolved rational-square case.

With the paper formula in #396, writing c_O for the tame evaluation depth and W for wild parity, the equality reads
    o_D(p) = sum_(O != identity) f_O c_O + W (mod 2),
and the normalized unit character of J_D equals that of the actual tame product. This is a consequence of squareclass equality, not an independent proof of #396. The Smith compression itself does not rely on #396 or GRH.

A uniform nonsquareness or strict consecutive-square gap for J_D would now discharge the global witness obligation; the exponent bound and fourth-power removal can reduce the relevant integer height. However no such bound/gap is established, no new degree is ruled out, and all-even o_D(p) remains a possible arithmetic obstruction. In particular neither the existence of a prime p<=n nor universal p>n existence has been proved here. #248/#323/#338/#342 escape mechanisms remain unaffected. No density inference or abstract replacement of actual harmonic quotients is used for the claim.

## 4. Independent exact computational verification

Python 3.13.5, SymPy 1.14.0: 500 deterministic synthetic direct-sum profiles (four primes), checking actual tensor orders, all cuts, exact fourth-power quotient, square quotient, exponent divisibility and the independently counted layer parities. Synthetic controls only verify the algebra. Independent integer multiplication matrices and Smith normal forms for n=7,9,25, with every determinant checked against the integer cyclotomic resultant, pass. At hard n=25, J_D has 820 bits and E_D 840 bits, E_D/J_D=31^4 exactly. This is a strict actual improvement, not a new solved degree.

A second strict hard-quarter control n=115²=13225, p=11, e=3, m=9: the gcd of H_9 and X^n-1 over F_11 is exactly (X-3)(X-9), both roots of order 5, with no other nonunit tame factor. Direct full 13225-term normalized harmonic sums at Teichmuller roots modulo 11^5 give depths 1 and 2, respectively. The sole nonzero conductor Smith profile is (2,1), yielding v_11(E_D)=5 and v_11(J_D)=1. This control is independent of the #400 prefix formula; no large full resultant computed and no priority claim on coverage of this degree.

Commands:
    python3 Yamamura/Research/check_actual_smith_odd_layer.py
    lake exe cache get
    lake env lean Yamamura/Research/ActualSmithOddLayer.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean 4.36.0 now compiles `Yamamura.Research.ActualSmithOddLayer`: kernel-checked pair factorization/gap/signed-square arithmetic, exact hard compression dimensions, the `31^4` compression certificate, and replay dimensions. Invariant-factor pairing, gcd/lcm sorting, actual multiplication cokernel, fourth-power energy quotient, resultant squareclass bridge, and concrete harmonic valuation transfer remain unformalized. Local verification: PASS exact Python/SymPy checker (500 synthetic profiles, exact actual integer Smith/resultant controls at `n=7,9,25`, strict hard `n=13225,p=11` compression `5` to `1`); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First remaining formal goal: formalize the interval count, comparator isomorphism and actual multiplication cokernel. First mathematical goal: bound the actual paired invariant-factor product between squares uniformly or force an odd layer count at a moving prime; no such step proved. Fixed Target/Result/graph/STATUS/route/workflow/verifier untouched.

## Lean verification status

`Yamamura.Research.ActualSmithOddLayer` now compiles under Lean 4.36 and is kernel-checked: divisibility pairing `a∣b → a·b=j·a²` (invariant-factor ratio as square times quotient), pair gap bound, signed square gap `z²=r+4t` for r∈{0,1} (mod-4 layer parity), and the n=25 fourth-power certificate `31⁴`. Registered as graph node `actual-smith-odd-layer-input`. Invariant-factor sorting, the actual cokernel, and the harmonic resultant bridge remain unformalized.
