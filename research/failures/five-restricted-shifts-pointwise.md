# Five restricted squarefree-order constructions do not cover every degree

Refs #1 (target/exploration), #177, #186, #188, and [odd-shift-three strategy](../strategies/odd-shift-three-primitive-witnesses.md).

False auxiliary claim: every hard-quarter odd square n has an admissible second-band prime p (2p^e<=n<3p^e, e>=1) satisfying at least one of the five exact squarefree-order conditions from these strategies.

Take n=49, Q=32. Odd exact orders >1 dividing s=7, (n−3)/2=23, (n+3)/4=13 are respectively 7,23,13; the first gives only p=127 (Phi_7(2)=127), and the other two force p>=2r+1>49/2. The even-order conditions ord_p(2)=2r with r dividing (n+1)/2=25 or n−2=47 give r=5 or 47; the former has only p=11 from Phi_10(2)=11, with 3*11<49<2*11², and the latter forces p>=95. Hence all five fail simultaneously.

The discriminant is nevertheless nonsquare at p=19 by the #151 second-band formula: (2^49+1)/3=14 mod19, a nonsquare. Its order 18 is outside these squarefree-order constraints. This is not a Yamamura counterexample.

Reproduce: python3 Yamamura/Research/check_odd_shift_three.py 200000 100000. Arithmetic checked; Lean/cache/project verifier not run. The individual candidate theorems remain valid, but their union is not a pointwise solution.
