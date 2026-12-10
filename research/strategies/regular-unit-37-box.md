# Regular small-prime units close the residual of the 3/7 exponent box

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7575700727)), #527, #13/#32/#199, #523/#524/#526. Exploration. This is a finite-box certificate and a reusable local unit procedure, not a proof for arbitrary square degrees.

## Exact regular unit

For a prime p∤n, p≤n, take p^e≤n<p^(e+1), m=floor(n/p^e), and write K_m(X)=Σ_(j=1)^m X^(j−1)/j over F_p. The normalized p^e F_n reduces to (X K_m)^(p^e). At a nonstationary degree, the normalized resultant is a unit. Since G_n(0)=1, deg G_n=n−1 is even, and n is an odd square, its residue gives the rational discriminant squareclass by taking the Legendre symbol of
`Norm_(F_p[X]/K_m^monic)(G_n mod K_m)`.
The swapped-resultant sign and the leading coefficient of K_m to the n−1 power are squares; the Frobenius exponent p^e preserves the symbol. The removed p-adic scaling is also a square. If the quotient norm is zero, this is a **singular** case and the regular test makes no claim.

To calculate G_n mod K_m even when K_m(1)=0, reduce X^n−1 modulo F=(X−1)K_m, then divide by X−1 exactly. X is a unit in this quotient. For the distinct irreducible degrees d of its squarefree part, let L=lcm_d(p^d−1). Then F divides X^(pL)−1: all distinct factors divide X^L−1, and raising to the pth power gives at least the needed multiplicity since deg F=m<p. Thus it is exact to reduce n modulo pL before the polynomial power. The distinct degrees are obtained by successive Frobenius gcds; this is not integer factorization of any discriminant or resultant. The resulting small norm is evaluated by Euclid. Selected controls also use the original full exponent and an independently computed multiplication determinant.

## Finite exact outcome

Among n=(3^u·7^v)^2 with 1≤u,v≤128 there are exactly 3,645 strict-Q3 cells. The #527 singleton method certifies 1,170. Applying the regular test at primes ≤43 (excluding 2,3,7) finds 2,415 more in the residual, bringing the exact combined coverage to 3,585. The remaining 60 cells are then tested with regular primes 47 through 257.

**All 60 remaining cells have a regular nonsquare unit**, so all 3,645 cells in the box are now certified. The eight additional first-hit primes and counts were p=47: 19; 53: 10; 59: 17; 61: 5; 67: 5; 71: 1; 83: 1; 89: 2. No p>89 was needed on the regular residual; the initial singleton catalog uses p≤463. The first regular hit for each of those eight added primes is independently checked with the full exponent and a multiplication determinant, in addition to the initial controls. This is a complete finite union certificate, not an extrapolation.

The script first regenerates the exact singleton catalog (including independent full-mask examples), then scans precisely its residual. A method-relative negative count is not a claimed counterexample. The finite proof does not assert that any prescribed larger (u,v), or any odd square whose root has other prime factors, has a witness. The largest mathematical gap remains a pointwise selector or a uniform structural nonsquareness argument.

Replay `node Yamamura/Research/check_regular_unit_37_box.js`. Lean 4.36.0 now compiles `Yamamura.Research.RegularUnit37Box` with no `sorry`: kernel-checked exponent-box dimensions, final-exception coordinate bounds, final witness-prime residue arithmetic, and exact replay dimensions. The finite-field quotient norm criterion, exponent-period transport, complete cell census, and actual discriminant bridge remain unformalized. PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Target/result/route/graph/workflows/verifier unchanged; first formal task is the general finite-quotient exponent bound and then the exact norm-squareclass bridge.

### Self-contained regular-only replay

`node Yamamura/Research/check_regular_only_37_box.js` checks all 3,645 cells directly by the regular-unit method at primes p≤89. It does not use the singleton catalog at all. Exact replay: 3,645 hits, no holes, and an independently checked full exponent and multiplication determinant for the first witness attached to each prime. The optional exponent-bound argument `256` has also passed: **14,578 of 14,578** strict-Q3 cells, all via regular primes at most 139. The only three cells not already certified at p≤89 are (u,v)=(76,182),(164,16),(197,62), witnessed respectively by p=97 (unit 23), 139 (unit 56), and 97 (unit 15). All three also passed independent full-exponent and determinant checks. No range beyond 256 is asserted.

## Lean verification status

`Yamamura.Research.RegularUnit37Box` compiles under Lean 4.36 and is kernel-checked: exact exponent-box dimensions (14,578 strict-Q3 cells), final exception cell coordinates `(76,182)`, `(164,16)`, `(197,62)`, witness prime arithmetic at `97`/`139`, and replay dimensions. Registered as graph node `regular-unit-37-box-input`. The regular quotient-norm criterion, exact exponent periods, and full-cell certification remain unformalized.
