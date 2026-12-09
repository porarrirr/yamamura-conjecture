# Alternating Smith quotient and the above-degree residual square gap

Refs #1 (target, exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550135594), #373/#386/#388/#391/#396/#397. Primary role: mathematical research. #397 supplies the exact actual norm cut energy and mod-four bound. This note proves that its lower bound is attained by permitting independent signs on the actual cyclic invariant factors rather than entire conductor columns. It obtains a smaller global squareclass representative and an above-degree gap criterion. It does NOT prove universal prime selection, a new solved-degree frontier, or that the gap hypothesis holds for all remaining degrees.

## 1. Sharp alternating quotient

Fix odd n>1, A=L F_n with L=lcm(1,...,n), and any nonempty collection B of divisors d>1 of n. Use the actual finite groups C_d=Z[X]/(Phi_d,A) of #373/#397, and their direct sum C_B. They are finite since F_n is nonzero at every complex nonidentity nth root (e.g. #396). Let the positive Smith invariant factors of C_B be t_1|...|t_h, including 1's if convenient, and set t_0=1. Let P_B=prod_d R_d=|C_B|. Set

    K_B = (t_h/t_(h-1)) (t_(h-2)/t_(h-3)) ... ,
    X_B = t_h = exponent(C_B).

The factors are integral. The adjacent pairs partition all indices (pad a leading 1 for odd h). Hence P_B=K_B S_B^2 with S_B the product of the denominators of these pairs. Also K_B divides X_B: X_B=prod_(i=1)^h (t_i/t_(i-1)), and K_B consists of a subset of these adjacent ratios. In particular K_B divides the lcm of the individual annihilator integers, not just the product of norms.

For each prime p write u_i=v_p(t_i), nondecreasing, and B_j=#{i:u_i>=j}=sum_d b_d(j) with b_d the actual Smith layers of #397. Expanding the alternating valuation from the largest invariant down shows

    v_p(K_B)=sum_(j>=1) (B_j mod 2)=o_B(p).

Indeed each layer includes exactly a terminal interval of the ordered invariants, whose alternating sum beginning with +1 is 0 or 1. This establishes simultaneous attainment at all primes. Equivalently, on the invariant-factor cyclic summands, the single alternating sign vector gives signed layer sums in {0,1}. No prime-dependent signs or factorization are needed.

Let E_B be #397's exact maximum-cut compression using whole-conductor signs. Its valuation is min over signs of the sum of squared signed layer sums. Each such signed sum has parity B_j. Its square is at least B_j mod 2 and congruent to that bit mod 4. Thus, for all B,

    K_B | E_B,  E_B/K_B is a fourth power in Z,
    P_B/K_B is a square in Z,  K_B | X_B.

This is strictly sharper than whole-conductor cuts as an integer size bound, and is the sharp layer-wise lower bound, not a stronger equivalence than #397's exact square test. It is an actual-module construction; no assumption of independent hypothetical profiles. It uses Smith normal form and exact integer operations without factoring. It may be expensive.

## 2. Arithmetic localization and a square-gap criterion above the degree

Take B={d>1:d|n} and n=s² odd. The discriminant identity disc(F_n)=n L^(-(n-1)) P_B (sign + since n=1 mod 8) gives [disc(F_n)]=[K_B] globally and in every Q_p. The all-depth valuations of #396 determine the actual local module layers: in a local DVR of ramification index e_d and residue degree f_d, a critical value of normalized valuation c contributes f_d min(e_d,max(0,e_d c-e_d(j-1))) to layer j, as in #373. L/p^floor(log_p n) is a unit, so it does not affect those valuations. #396 gives the tame and wild values c for odd p<=n, including zero-first-digit cases. No depth cut is required; #391 provides the tame filtration. The prime 2 can instead be read from the integral Smith computation; in the hard quarter the known dyadic discriminant class is square.

Remove the exact small-prime part:
    K_> = K_B / prod_(p<=n) p^v_p(K_B),
    X_> = X_B / prod_(p<=n) p^v_p(X_B).

Then K_> divides X_>. If any p<=n gives a nonsquare class, we have the required witness already. Otherwise all v_p(K_B) at these primes are even, so K_> has exactly the discriminant squareclass globally. In particular, with P0 the least prime > n, the following is an unconditional sufficient exclusion for each prescribed n:
    1 < K_> < P0².
Every prime factor of K_> exceeds n. A composite K_> would be at least P0², so K_> itself is prime and has odd valuation in the discriminant. In fact one may replace the upper bound by X_><P0² if K_>>1, or replace it by the condition X_> is squarefree and K_>>1 (the latter need not be easier to check).

The same gap theorem applied to the larger E_B after small-prime stripping cannot certify cases where E_> already exceeds P0², while K_> can. The local strict inequality below establishes a genuine compression improvement for actual modules, not an example of the full global gap succeeding on a previously unresolved degree.

For p>n the cyclotomic polynomials Phi_d are pairwise coprime mod p, since X^n-1 is separable. Chinese remaindering identifies the p-primary module C_B with the p-primary part of Z[X]/(G_n,A), G_n=(X^n-1)/(X-1). Thus K_>, X_> may be computed from the single multiplication matrix on G_n, ignoring primes <=n. Its exponent equals the order of 1 in the quotient ring: an integer killing 1 kills every element, and conversely. Equivalently it is the least positive denominator clearing the coefficients of the rational inverse of A modulo G_n. The same argument applies to each Phi_d for X_B. This connects the residual square-gap bound to the actual harmonic Bezout denominator, without computing a tensor matrix or enumerating conductor cuts.

## 3. Strict actual checks

Independent exact Python/SymPy 1.14.0 replay computed integral multiplication matrices, their Smith forms, determinants, all whole-conductor cut products and alternating quotients:
* n=9, B={3,9}: bit lengths (P,E,K,X)=(89,89,89,89).
* n=25, B={5}: (138,148,128,133), strict.
* n=49, B={7}: (427,427,427,427).
* n=15, B={3,5,15}: (257,281,233,245), strict.

An actual hard-quarter degree n=115²=13225 has p=11, e=3, m=9. The gcd of H_m and X^n-1 over F_11 is exactly X²+10X+5=(X-3)(X-9), with both roots of order 5. The normalized harmonic values p^e F_n at the exact mod-1331 fifth-root lifts 124 and 735 are 1023 and 242, respectively, so their depths are exactly 1 and 2. These full sums were computed independently of the leading-band formula. Since p does not divide n all other actual columns are units. The only nonzero Smith profile is b_5=(2,1). Thus v_11(E_B)=5, v_11(K_B)=1, v_11(X_B)=2, a strict four-power reduction at a real hard-square degree, and 11 is a witness. This degree is already within #250, so there is no new degree coverage claim.

## 4. Remaining mathematical gap

The compression removes excess even-layer energy, but neither K_> > 1 nor a suitable square-gap bound on K_> or the inverse denominator has been proved for arbitrary fixed hard n. In particular K_>=1 and K_> a nontrivial square remain possible under the stated constraints. The universal existence problem of #396 is unchanged logically, and #323/#338/#342 escape barriers remain. A useful next target is a uniform above-degree denominator bound or independent exclusion of the residual square case for actual harmonic inverses. Do not infer that reduced size implies nonsquareness. No GRH is used.

Lean 4.36.0 now compiles `Yamamura.Research.AlternatingSmithExponent`: kernel-checked adjacent factorization, residual square-mod-four arithmetic, factor bounds, exact strict hard compression dimensions, and replay dimensions. Smith invariant factors, alternating layer parity, CRT single-matrix identification, inverse-denominator bridge, actual cyclotomic module structure, and concrete valuation transfer remain unformalized. Local verification: PASS independent Python checker (four exact matrix tests, hard `n=115^2,p=11` full sums with compressed valuations `(5,1,2)`); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Independent executed Python checker passed four exact matrix tests and the hard full-sum check. A broader integral Smith attempt including d=49 timed out; no claim about that matrix. Reproduce:
    python3 Yamamura/Research/check_alternating_smith_exponent.py
    lake exe cache get
    lake env lean Yamamura/Research/AlternatingSmithExponent.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First formal goal: compile the elementary pair factorization, then Smith invariant-factor decomposition and layer parity. Fixed Target/Result/graph/STATUS/route/workflow/verifier unchanged. Draft per AGENTS.md.

## Concurrent review through #404

#402 and #403 independently obtained the alternating Smith quotient, exponent divisibility, fourth-power comparison, and the same n=115²,p=11 control. #404 independently extends that compression to an actual-character size dichotomy using Burgess, including a stronger small-prime witness threshold for a nontrivial squarefree kernel. Credit these results explicitly; the core compression and hard control here are independent corroboration, not a new theorem relative to those PRs. The distinct component in this note is the above-degree CRT identification with the single harmonic multiplication matrix and the exact interpretation of its exponent as the minimal rational inverse denominator, with its elementary residual gap criterion. No novelty claim beyond this connection; the gap is conditional and #404 provides stronger character thresholds. No new degree exclusion or universal proof.

## Lean verification status

`Yamamura.Research.AlternatingSmithExponent` now compiles under Lean 4.36 and is kernel-checked: pair factorization `u(uk)=k·u²`, adjacent-pair compression `(bd)(ac)²`, square mod-four bit `z²%4=z%2` (layer parity extraction), and residual factor bound. Registered as graph node `alternating-smith-exponent-input`. Smith invariant factor layer parity, the single-matrix CRT, and the harmonic inverse denominator bridge remain unformalized.
