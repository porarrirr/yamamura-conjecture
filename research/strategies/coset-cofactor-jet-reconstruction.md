# Reconstruct a high-multiplicity coset cofactor from its forced local jets

Refs #1 (scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7582321417), #251, #253, #414, #434, #550, #551, #552. Mathematical research; standalone on main. The original Cauchy orbit-count idea is dominated by #253's stronger capacity. The new step is to extract *jet data for the complementary factor* from the exact coset differential equation, not just the multiplicity. This gives a structural arithmetic test of whole families of splitting types and does not merely extend a prime table.

## 1. The forced remainder

Let \(n=Jm\) be odd, \(p>n\) a prime and \(F_n=1+\sum_{k=1}^n X^k/k\) over \(\mathbb F_p\). Use #253's polynomial
\[
 T(Y)=1+(J-1)!\sum_{k=0}^{m-1}\frac{Y^{k+1}}{\prod_{r=1}^J(Jk+r)},\qquad
 S(Y)=\frac{Y^m-1}{Y-1}.
\]
Let \(G\) be any nonconstant monic divisor of \(S\). Write \(K=\deg G\) and \(\delta=m-(J+1)K\). Here \(G\) describes the *proposed* projected support. Assume the full coset \(x^J=y\) consists of zeros of \(F_n\) at every root \(y\) of \(G\). Then #253 proves \(G^{J+1}\mid T\), so \(V=T/G^{J+1}\) has degree \(\delta\). We derive a forced representative \(V_h\) of \(V\) modulo \(G^h\) for every \(h\ge1\) with \(J+h<p\), without forming the harmonic coefficients of \(T\).

In \(A=\mathbb F_p[Y]/G\), let \(y\) be the class of \(Y\) and put \(B=y(1+u)^J\). The substitution \(P(Y)\mapsto P(B)\) sends \(G\) to \(u\) times a power-series unit: its linear coefficient is \(JyG'(y)\), a unit since \(G\mid S\), \(p>n\) and \(S\) has simple nonidentity roots. It therefore induces an isomorphism
\[
 \mathbb F_p[Y]/G^h \;\xrightarrow{\sim}\; A[u]/u^h .
\]
For the inverse, write a candidate in digits \(\sum_{i=0}^{h-1}G^i W_i\) with \(\deg W_i<K\). At each step its \(i\)-th coefficient in \(u\) changes by \((JyG'(y))^i W_i(y)\). This starts at \(i=0\) and trades a unit at every step. In particular, this remains valid for a reducible, squarefree \(G\).

The coefficient formula for \(T\) gives the exact equation
\[
 \prod_{r=0}^{J-1}(D-r)T=(J-1)! Y S,\qquad D=JY\frac{d}{dY}.
\]
At \(Y=B\), the chain rule transports \(D\) to \((1+u)d/du\). The falling product transports to \((1+u)^J d^J/du^J\), by induction with the product rule. Cancelling the unit \((1+u)^J\) gives
\[
 \frac{d^J}{du^J}T(B)=(J-1)!y \, \frac{(1+u)^n-1}{y(1+u)^J-1}.
\]
The denominator is a unit, and \(y^m=1\) was used. Define \(R_i=[u^i]((1+u)^n-1)/(y(1+u)^J-1)\). The initial coefficients of \(T(B)\) below \(J+1\) are zero. For \(1\le i\le h\), the coefficient at \(J+i\) is
\[
 \frac{(J-1)!i!}{(J+i)!}\,y R_i.
\]
Thus computing binomial coefficients only through index \(h\), dividing by \((G(B)/u)^{J+1}\) and inverting the digit map gives \(V_h\). Every factorial is a unit by the hypothesis \(J+h<p\). Both division and the digit inversion need only unit operations in \(A\).

**Necessary cutoff.** If \(\delta<hK\), actual support implies \(\deg V_h\le\delta\) and \(V_h=V\). This uses the uniqueness of the polynomial remainder of degree \(<hK\). A passing degree test is only necessary. Optional exact converse: if the computed \(V_h\) passes the degree test, \((h+1)K>m\) and \(G^{J+1}V_h\) has constant term 1, then it equals \(T\). Indeed the differential equation for this candidate holds modulo \(G^{h+1}\) by construction (each derivative loses at most one order), so it holds identically by degree. In degree at most \(m\), the Euler product's kernel is exactly the constants: on \(Y^a\), \(1\le a\le m\), all \(Ja-r\) are integers in \([1,n]\). The constant term then fixes the candidate. Alternatively, the exact identity can always be tested with the original \(T\) and its Euclidean remainder.

For comparison, the first two forced quotients have short expressions modulo \(G\). Put \(c=m/(J^{J+1}(J+1))\), \(U=c/(y^J(y-1)G'(y)^{J+1})\). Then
\[
 V(y)=U,\qquad
 V'(y)=U\left[
 \frac{1}{J+2}\left(\frac{m+1-(J+1)^2/2}{y}-\frac{2}{y-1}\right)
 -\frac{J+1}{2}\frac{G''(y)}{G'(y)}\right].
\]
For example, these follow by writing the first two ordinary coefficients of the Euler product as \(J^J Y^J\) and \(J^J(J-1)^2Y^{J-1}/2\), differentiating the equation once and twice at the root, and comparing the two lowest Taylor coefficients of \(G^{J+1}V\). The correction digit from the first remainder \(V_1\) to \(V_2\) is \((V'-V_1')/G'\) reduced modulo \(G\). The replay also checks these expressions against the independent binomial change.

## 2. Uniform strict-Q3 exclusions, not finite probe scans

Take odd \(a\), \(k=a^2-2\) and prime \(J=2k+1\), with \(n=(Ja)^2\), \(m=Ja^2\). Suppose
\[
 \operatorname{ord}_J(p)=k,\qquad \operatorname{ord}_{J^2}(p)=Jk.
\]
If \(p>n\) divides the **actual** \(R_{J^2}(n)=\operatorname{Res}(\Phi_{J^2},L_n F_n)\), choose an annihilating primitive \(J^2\)-th root \(z\). The orbit over \(\mathbb F_{p^k}\) of \(z\) has size \(J\), and exhausts the fiber of \(y=z^J\). Over \(\mathbb F_p\), the orbit of \(y\) has size \(k\) and consists of a quadratic-residue coset modulo \(J\). Thus it gives one of the two monic degree-\(k\) factors of \(\Phi_J\) as \(G\). The old multiplicity budget permits precisely this test: \(\delta=m-(J+1)k=3k+2\). Up to three jets the degree bound is vacuous; four jets can exclude it.

### Characteristic-zero certificate

Write \(\eta=\sum_{r\in(\mathbb Z/J)^ {\times2}}\zeta^r\) for a primitive complex \(J\)-th root \(\zeta\), with the sum over the nonzero squares. The other period is \(-1-\eta\). Since \(J\equiv3\bmod4\), \(\eta^2+\eta+(J+1)/4=0\): writing \(\tau=2\eta+1=\sum_r(\frac rJ)\zeta^r\), complex conjugation gives \(\bar\tau=-\tau\), and \(\tau\bar\tau=J\) by summing \(\sum_{t\ne0}\zeta^{(u-1)t}\) at each \(u=r/t\). The same identities apply in any characteristic \(p>n\) since they use only the nonidentity root-of-unity geometric sum. Expanding the square-coset factor over \(\mathbb Z[C_J]\), each coefficient takes a common value on either nonzero squareclass; grouping it gives the exact monic \(G\in\mathbb Z[\eta][Y]\). Its conjugate is the other factor, and their product is checked to be \(\Phi_J\).

Compute \(V_4\) in this quadratic field. Reduction to either of the finite-field factors is valid at every \(p>n\): the proof uses only integer binomial coefficients, the rational scales \((J-1)!i!/(J+i)!\), and explicit units in the quotient. For \(Y^J=1\) modulo \(G\) these include
\[
 Y^{-1}=Y^{J-1},\quad (Y-1)^{-1}=J^{-1}\sum_{r=0}^{J-1}rY^r,\quad
 (G')^{-1}=J^{-1} Y(Y-1)\overline G\pmod G.
\]
The last two equations follow by differentiating \((Y-1)\Phi_J=Y^J-1\) and \(\Phi_J=G\overline G\) at the roots. All denominators have prime factors \(\le n\). The same polynomial operations therefore yield the required \(V_4\) after reducing to either period. If all its coefficients above \(\delta\) vanished at a given prime, that prime would divide the numerator of the rational norm of **each** such coefficient of the characteristic-zero \(V_4\). Using the other period conjugates the coefficients and leaves their norms unchanged.

The two independent exact certificates are:

| Strict-Q3 degree | \(J\) | \(k\) | \(\delta\) | nonzero norm rows | gcd of norm numerators |
|---:|---:|---:|---:|---:|---:|
| \(235^2=55{,}225\) | 47 | 23 | 71 | 20 | 1 |
| \(2629^2=6{,}911{,}641\) | 239 | 119 | 359 | 116 | 1 |

Therefore **no** prime of the specified nonsplit order divides \(R_{47^2}(235^2)\) or \(R_{239^2}(2629^2)\), respectively. This is uniform in the prime, including arbitrarily large primes and either quadratic period. For \(p\le n\) in the same order type the usual leading digit bound already suffices: the normalized reduction is a scalar times \(H_b^{p^e}\), with \(b=\lfloor n/p^e\rfloor<p\), so a primitive \(J^2\)-th root in its support must have residue degree at most \(b\le\sqrt n-1\), whereas \(Jk>\sqrt n\) at both anchors. No claim about the ramified prime \(J\) is included.

At the concrete probes \(p=55{,}229\) and \(p=6{,}911{,}701\), the two individual full-defect capacity bounds are \(51{,}888\le55{,}225\) and \(6{,}825{,}840\le6{,}911{,}641\), and the #434 triangular caps also permit the respective orders (\(1{,}081\le2{,}731\) and \(28{,}441\le68{,}507\)). The two computed fourth remainders at each probe have degrees 91 and 475, respectively, above the allowed 71 and 359. The independent original degree-\(m\) compressed gcds are both units. The strict strengthening concerns these eligible orbit sectors, not first nonsquare coverage of these degrees.

### Independent row-norm closure at \(235^2\) and below-degree checks

For \(n=235^2\), the two actual ordinary decimation rows at residues \(r=1,2\) are
\(\sum_{h=0}^{1174}Y^h/(47h+r)\). At any above-degree nonsplit prime for \(47^2\), both rows must vanish at the same primitive 47th root (the relative power basis, or the full fiber criterion of #253). Fold each to length 47 and clear its own exact denominator; the integers have no denominator prime greater than \(n\). The two exact integer norms have 349,837 and 353,348 bits and gcd \(47^{91}\), with independent finite-field reductions. This excludes **all** above-degree nonsplit primes for the actual \(R_{47^2}(235^2)\), including the orders that the four-jet certificate does not address. The proof is an independent application of the known row projection, not a consequence of the four-jet bound.

For \(p\le n\), a nonsplit prime has residue degree \(Jf\) with \(f=\operatorname{ord}_J(p)\). The leading polynomial \(H_b\) is divisible by \(X\), so nonzero primitive support requires \(Jf\le b-1\). This implies \(p\le n/(J+1)\) because \(b\le n/p\). Exact arithmetic tests all the surviving primes in that finite interval (six at \(235^2\), eighteen at \(2629^2\)); the gcds with \(X^{J^2}-1\) and \(X^J-1\) coincide, so no primitive \(J^2\) root survives. Hence no nonsplit prime away from \(47\) divides the actual \(R_{47^2}(235^2)\) at all, and the same below-degree statement holds for \(R_{239^2}(2629^2)\). Above-degree nonsplit orders other than \(119\) for the 239-sector are not excluded here.

## 3. Verification and limitations

From this branch:

```sh
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 Yamamura/Research/check_coset_cofactor_jets.py --pair-control
python3 Yamamura/Research/check_quadratic_coset_sector.py --second
lake exe cache get
lake env lean Yamamura/Research/CosetCofactorJets.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

Python 3.12.16, python-flint 0.9.0, SymPy 1.14.0. The complete first checker took 9.99 s wall time and 68,320 KiB peak RSS. The two characteristic-zero sector checks took 15.71 s and 71,164 KiB. The first checker compares 150 exact Euler/actual quotient depth controls, using depths 1–6. It includes positive actual \(n=25,p=751\) quotient controls and a passing-but-not-supported short degree control at \(n=9,p=19\). Optional two-jet pair control at \(n=1335^2\) tests the gain over the first remainder on 2048 pairs of degree-55/165 factors; the individual full-defect bound already excludes those conductors, so it is only a regression test of the two-jet mechanism.

The characteristic-zero replay uses quadratic-period arithmetic over rational FLINT polynomials, verifies \(G\overline G=\Phi_J\) and each inverse, and proves the stated gcds. Reductions of the characteristic-zero series at both periods match independent finite-field arithmetic. Hashes of the indexed rational norm rows: `be7b054dfe5a783ef8dfb6f8e22a32b85fed73d4bcbe85e5e18250002bcace1f`, `49ec0c7ba52ecaa6da1a7e7b9aa5e8538b78b086d290595316f5de505f68523d`. These are exact arithmetic certificates, not Lean evaluation of the large integers.

Lean 4.36.0 ordinary project verifier and both kernel replays passed (4,196 build jobs; six direct and 3,090 transitive imports for the new module); all eight repository tests passed. Lean checks the Euler binomial conjugation, its falling powers and the resulting forced coefficients, the leading derivative coefficient and all-order uniqueness of a translated triangular operator, the first two local factor coefficients, the cofactor correction, and the monic remainder degree test. The construction in the quotient algebra, cyclotomic resultant bridge, and norm-gcd application are the paper proof plus the independent exact checker, not yet connected to the fixed target. No target, result, graph, workflow, toolchain or verifier edits. No claim of a nonsquare discriminant follows from a support exclusion alone.

First remaining mathematical goal: obtain a forced odd-support prime in an excluded crossing sector (or extend this cofactor obstruction to far-from-capacity and fully split sectors). A small residual cofactor is essential to the cheap degree contradiction; equally large positive results for thin or split sectors do not follow from these two uniform exclusions.

## Lean verification status

`Yamamura.Research.CosetCofactorJets` compiles under Lean 4.36 and is kernel-checked: the transported Euler conjugation, forced small binomial jets, operator uniqueness, local cofactor coefficients, and the remainder degree criterion. Registered as graph node `coset-cofactor-jets-input`. The exact gcd closures and the fully split sectors remain unformalized.
