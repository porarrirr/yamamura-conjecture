# Exact 13-adic square class in the third leading-digit band

Refs #1, #2, #11, #18, #21, #24. Mathematical research, exploration, target node. No route change. The mod-13 cubic factor identity is Lean verified, while resultant/Hensel reduction is not. This concerns a repeated root of H3 in characteristic 13, rather than the simple root of H2 in #21 or the nonsingular quadratic in #18.

## Claim

Let p=13, e>=1, q=p^e, n=1 mod 4, p not dividing n, and 3q<=n<4q. Let A=q F_n, G=(X^n-1)/(X-1). Write [a] for the square class of a in Q_13. Let z in Z_13 be the unique root of z^2+z+1=0 congruent to 9 mod 13. Then

* if 3 does not divide n, [disc(F_n)]=[n];
* if 3 divides n, [disc(F_n)]=[n A(z)].

This is an exact local reduction even for deep singular valuations. It does not assert all degrees in the band have nonsquare discriminant.

Proof: the discriminant identity gives D=n q^{-(n-1)} Res(G,A), with positive sign since n=1 mod 4. The power of q is a square. All coefficients of A are 13-integral, and reduction is
A mod p = (X+X^2/2+X^3/3)^q = (9 X (X-9)^2)^q. The base cubic identity is kernel-checked in `Yamamura.Research.ThirteenAdicCubicFactor`; the Frobenius power and resultant reduction remain unformalized.
The equality follows by reducing the terms with maximal p-adic denominator, then applying Frobenius. G mod p is squarefree because p does not divide n. In an unramified splitting field, all its roots are units, and the product of the roots is 1 since n is odd. The reduced polynomial has just the nonzero root 9, of order 3. If 3 does not divide n, Res(G,A) is a unit whose reduction is a square in F_p: the factor X contributes product 1, 9 is a square, and the product of (root-9)^2 is a square of a base-field resultant. If 3 divides n, G=(X-z)G1 over Z_p, and the mod-p roots of G1 exclude 9. Their product is 1/9, a square. Therefore Res(G1,A) is again a unit with square reduction, hence a square in Q_p by Hensel's lemma. Multiplicativity gives the claimed class. In either case the squared product is in F_p, not merely in its algebraic closure, since the root product and the evaluation of the monic complement at 9 are in F_p. A(z) is nonzero: in the complex embedding sending z to exp(2*pi*i/3), the imaginary part of F_n(z) is proportional to the strictly positive sum of 1/(3j+1)-1/(3j+2) for 0<=j<n/3. Thus its p-adic valuation is finite.

## Exact scalar computation

For k>=1 define S_r(z)=sum_{1<=i<=r,p∤i} z^i/i in Z_p. Grouping terms by the exact p-valuation of their indices gives
A(z)=p^e + sum_{j=0}^e p^j S_floor(n/p^(e-j))(z).
Here z^(p^a)=z because p=1 mod 3. Modulo p^k only j<k need be retained. To compute S_r modulo p^h, reduce r modulo 3p^h: each complete block of this length vanishes, by grouping indices differing by p^h and using 1+z+z^2=0. This yields exact modular evaluation with at most sum_{h=1}^k 3p^h summands, independent of the degree for fixed precision. Increasing k until the residue is nonzero terminates, by the nonvanishing above.

Explicit second-digit table: d=floor(n/p^(e-1))-39, 0<=d<=12. Since z=22 mod 169 and S_3(z)=z/2-1/6, S_3(z)/13=3 mod 13. The table of A(z)/13 mod 13 for e>=2, indexed by d, is
3,12,7,3,2,0,11,3,5,8,5,10,9.
For e=1 add 1. Thus whenever 3|n, e>=2 and d!=5, the discriminant has odd 13-valuation (exact valuation 1-e(n-1)), so is nonsquare. For d=5 and e>=2 let t=floor(n/p^(e-2))-44p. Using z=1036 mod 2197, S_3(z)=884 mod 2197 and S_44(z)=166 mod 169 gives A(z)/169 mod 13, for e>=3:
0,1,12,0,10,4,11,0,6,2,6,8,5.
For e=2 add 1. Nonzero entries give exact valuation 2; the class is then decided by the Legendre symbol of n times that entry. Zero entries require more digits; the scalar reduction remains exact at arbitrary precision.

## Infinite square-degree family

For every integer h>=3 let s=2*13^h-5 and n=s^2. Then s is odd, 3|s, 13∤s, e=2h, and n is in the third leading band with d=12: indeed n=4*13^(2h)-20*13^h+25, and 20*13^h-25 < 13^(2h-1) for h>=3. Therefore v_13(D)=1-e(n-1) is odd. This family includes infinitely many degrees in the difficult dyadic third quarter from #9: log_2(n)=2+2h log_2(13)+o(1), and log_2(13) is irrational. Density of irrational rotations implies infinitely many h with 3/2 < n/2^floor(log_2(n)) < 7/4, by selecting an interior subinterval to absorb the o(1). For h=4, n=3262351689 and the dyadic base is 2147483648.

Controls: n=87^2=7569, e=3, gives valuation 2 and unit 6, a nonresidue. n=1125^2=1265625, e=5, gives valuation 2 and unit 10, a residue; this is a local square, NOT a counterexample to the conjecture. n=14577^2 gives valuation 4 with square unit. The method does not cover 13|n or other leading digits and does not prove universal nonsquareness.

## Replay and next formal obligation

Run python3 Yamamura/Research/thirteen_adic_double_root.py (Python 3.13.5, SymPy 1.14.0). Independent direct coefficient evaluations at the lifted cube root matched 171/171 for e=1,2,3 and precision k=1,2,3, sampled with step max(1,13^e//21) over the third band. Exact integer resultant tests n=41,45,49 matched predicted parity and unit character (3/3). Exploratory scan of s=3,9,...,19995 with 13∤s and leading digit 3: 451 cases at precision 5, no inference about all n. Lean/lake unavailable; standard harness and kernel verification not run. The mod-13 polynomial identity is now formalized. First remaining formal obligation: multiplicative resultant with monic G1, then the base-field square reduction and Hensel lifting. Next on Lean 4.36.0 checkout: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Target, graph, active route unchanged.
