# A three-scale first-band witness and an external compatibility test

Refs #872, #904, #223, #252, #258, #298, #303, #321. This is not a selection of
a final route. The project declarations are in
[QuadWindow](../../Yamamura/Research/QuadWindow.lean) and
[AlternateCutoff](../../Yamamura/Research/AlternateCutoff.lean). This note
records the mathematics and a **separate** test of the proposed external
provider. Project CI does not build or admit the external provider.

## Mathematical input and output

For squarefree $d>1$ with $d\equiv1\pmod4$, put
$Q(t)=t(1-t)$ on $(0,1]$ and zero elsewhere, and write
$$
\Delta_d(x)=\sum_{1\le k\le x}(1-(k/d))\Lambda(k)Q(k/x),
$$
using the Jacobi symbol. The one input `BetaEstimate` is, for every real $x\ge1$,
$$
|\Delta_d(x)-x/6|\le (13\log d/50+1/4)\sqrt{x}+\log d+141.
$$
This is neither the pair of unsmoothed estimates in #252 nor the pair in #223.
In particular it does **not** require $d\le\sqrt{x}$.

Let $n\equiv1\pmod4$ be nonsquare, and write $n=s^2d$ with $d$ squarefree.
Take the combination
$$
\Delta_d(n)-\tfrac98\Delta_d(3n/4)+\tfrac14\Delta_d(n/2).
$$
The linear and quadratic coefficients in $k/n$ both cancel for $k\le n/2$;
the contribution also vanishes at $k=n$. The main term is $3n/64$.
For $n\ge53667$ we have $\sqrt n\ge230$ and $\log n\le\sqrt n/20$;
each of the three errors before weighting is at most $13n/1000+\sqrt n$.
Thus the expression is strictly greater than $5\sqrt n/4$.

If every prime $n/2<p<n$ saw $n$ as a square, then $p\nmid n$ and by
quadratic reciprocity $(p/d)=1$. All surviving terms come from higher prime powers.
There is at most one in this open interval for each prime base, and the
base is at most $\sqrt n$ (#321). The factor multiplying each $\Lambda(k)$ is at most $5/8$ and
$\vartheta(\sqrt n)\le(\log4)\sqrt n$. This contradicts the lower bound.
The checked finite range from #252 covers smaller n, **including primes**.
This proves `all_firstBand_of_beta`, with its input still explicit.

Separately, the eight #223 shards at
`0b0da0b20e39172613108e07e35e0c6069467a98` imply
`finite_band_131071` for all composite nonsquares $n\equiv1\pmod4$
below 131072, with no analytic hypothesis. Together with #904 the new unconditional prefix is exactly
$1\le n\le131071$ as a sufficient range (not a maximality claim): #904
handles small $n$, primes and even squares directly and has a larger verified
odd-square prefix. The remaining composite case is the finite theorem above.
The alternative two-estimate
route `firstBand_of_alt_estimates` is separate from the smoothed route.

## Reproduce the optional cross-PR check

These snippets are a test harness, not part of the project proof graph.
Use a separate scratch directory. This procedure does not alter the checkout,
Target, existing verification files, workflow, package or lockfile. It does not
fetch an external prebuilt GRH proof. It only uses the GRH **statement** for
the conditional test. Use Lean 4.36.0 and the common pinned Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The external source pins are:

* [#904](https://github.com/porarrirr/yamamura-conjecture/tree/037ad90d378dfb431fe15b7d0d931c13a5e40d86) for the supplied global reduction.
* [K2](https://github.com/Visio-Vanitas/buchstab-switching/tree/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2)
  for the ordinary quadratic-kernel smoothed estimates (not a Chen theorem,
  asymptotic progression range, or finite sieve certificate).
* [#258](https://github.com/porarrirr/yamamura-conjecture/tree/c3d8050a4eaf9311f9384fcbfa3c4fe5cc290571/vendor/grh)
  for the read-only statement comparison. No GRH axiom is introduced.

From the root of this PR, after the ordinary project tests, run the following
in one Bash session. GNU tar, Git, curl and Python 3 are assumed.

```bash
set -euo pipefail
BASE="$PWD"
T="$(mktemp -d)"
mkdir -p "$T"/{combined,k2,provider}
curl -fsSL --retry 3 https://codeload.github.com/porarrirr/yamamura-conjecture/tar.gz/037ad90d378dfb431fe15b7d0d931c13a5e40d86 |
  tar -xz -C "$T/combined" --strip-components=1
for file in EffectiveQuadraticConsumer QuadraticPrimeSumCharacter FiniteFirstBandWitness \
  FiniteFirstBandData{0..7} FiniteFirstBandAll QuadWindow AlternateCutoff; do
  cp "$BASE/Yamamura/Research/$file.lean" "$T/combined/Yamamura/Research/"
done
(cd "$T/combined"; lake exe cache get
 lake build Yamamura.Research.GlobalReduction Yamamura.Research.AlternateCutoff)
curl -fsSL --retry 3 https://codeload.github.com/porarrirr/yamamura-conjecture/tar.gz/c3d8050a4eaf9311f9384fcbfa3c4fe5cc290571 |
  tar -xz -C "$T/provider" --strip-components=3 --wildcards '*/vendor/grh/*'
(cd "$T/provider"; lake exe cache get; lake build Statements)
# Obtain only the 41-file K2 import closure and its lockfiles.
(cd "$T/k2"; python3 - <<'PY'
from pathlib import Path
import subprocess
base='https://raw.githubusercontent.com/Visio-Vanitas/buchstab-switching/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/'
manifest = """
0d6c43d5c20207f58c1b0582542cbefd466726f6 BuchstabSwitchingK2/FiniteSlabs/OrdinaryProgressionBounds.lean
067745a022828b1858376e6bdfa0d1eb9624968b BuchstabSwitchingK2/FiniteSlabs/OrdinaryProgression.lean
a49b1a4f78429f3f7647ed0eab91626b55a7e1b7 BuchstabSwitchingK2/FiniteSlabs/CertTypes.lean
d56ee69de6beb10a6e2b688ae40931a44e93bce6 BuchstabSwitchingK2/External/SmoothExplicitFormula/CesaroExplicitFormula.lean
c75d503679b614b4b18ab09b4a9b63c4e24b9ed3 BuchstabSwitchingK2/FiniteSlabs/GridInterval.lean
d05471a9c480fc996ed10c28a8d06a4b7bea4aa6 BuchstabSwitchingK2/External/SmoothExplicitFormula/BochnerWeilExplicitFormula.lean
c6890373101195b3e5c7581de336845c344ba980 BuchstabSwitchingK2/External/SmoothExplicitFormula/MellinDirichletIdentity.lean
746420c62346adf07d1c78d86f9a96608bf1e9ab BuchstabSwitchingK2/External/SmoothExplicitFormula/RectangleResidueMultiplicity.lean
a74b379e4cd058f0723e4c26c2f26043d66c4a25 BuchstabSwitchingK2/External/SmoothExplicitFormula/RightHalfPlaneLandau.lean
38612e86b073b5d1d059bb3b704145a02df3d01a BuchstabSwitchingK2/External/SmoothExplicitFormula/BochnerKernel.lean
348f0238132ae0759feee43101588f829caaaf42 BuchstabSwitchingK2/External/SmoothExplicitFormula/KernelMellinDecay.lean
80194fff5f4d6b4726eb9a78463b6f024f97161e BuchstabSwitchingK2/External/CitedPremisesK2.lean
bd91047d7a0b25200b092174be87f26a65020143 BuchstabSwitchingK2/External/KernelSieveAssemblyK2.lean
738f88283e1b27baf68018a1294f45426f22e71f BuchstabSwitchingK2/External/TranscendentSmoothBridgeK2.lean
35ce8ab029b24fcbaed8850a9c955e7d2ef580de BuchstabSwitchingK2/Sieve/RealToRatBridge.lean
4200ea828b29e5f47125dafd3ebfe7706bf9a6d8 BuchstabSwitchingK2/Sieve/KuhnRichertNonSwitching.lean
21c3eb5b682a34826416b2faf5ace6143c6dae88 BuchstabSwitchingK2/Main.lean
51edc0b52066fbba6cb03689ec387137d1c94e70 BuchstabSwitchingK2/Certificates/Soundness.lean
1d23aadb9d9028b3bb67f655b4bc4f7b6fa4f79d BuchstabSwitchingK2/External/SmoothedBilinearDispersion.lean
8634b5754a578a26d52c6c1eaf5d2c68abebbc59 BuchstabSwitchingK2/External/LargeSieve/MultiplicativeLargeSieve.lean
17eb5c7355f2856c32a00650e6e63f19f476c5e5 BuchstabSwitchingK2/Core/ShiftedPrimesK2.lean
6d9f89dbc5220b9aaac8bb3c4d9125ce7b932058 BuchstabSwitchingK2/External/FiniteVerification/SmallEven.lean
54e548c88350da601dcb884c650059a2538eba4e BuchstabSwitchingK2/External/CharacterSums/DirichletGRH.lean
710552fd76eaca886cd2c1376e6d6110027fcfe8 BuchstabSwitchingK2/Sieve/WeightedSmoothedSwitching.lean
cda3e6fb1a3658e5adcd3e50fb1a3fd5ffa8fad8 BuchstabSwitchingK2/Sieve/SelbergL1Cancellation.lean
dfe91ee8bbc2695ba6beeb9a5f115e23c85e51b9 BuchstabSwitchingK2/Sieve/WeightedQuadraticSwitching.lean
8e5a3e6caf7cc5f91b41b41087b138a974fac8f7 BuchstabSwitchingK2/Sieve/BSetSieveBridge.lean
c8d6bccce982040413d41b4ab75ac6db3ad904e6 BuchstabSwitchingK2/External/Bridge.lean
797e8312780600d52eb40cff554f4965b1cc86e5 BuchstabSwitchingK2/Core/ShiftedPrimesK2/Sets.lean
403d1478a828ce9f0fa72a16c14a7cb3458fb7be BuchstabSwitchingK2/Sieve/ChenSwitching.lean
17706d2c7917456939ec6a610dc3e2645057af8a BuchstabSwitchingK2/External/LargeSieve/AdditiveLargeSieve.lean
7e06049400d6acf8d396bc57d26a38fbd5fd6a15 BuchstabSwitchingK2/Core/MultiplicativeOmega.lean
0e01562156c442bc7b0125685320e12c0be3ab48 BuchstabSwitchingK2/Core/ShiftedPrimesK2/TriplesInjectivity.lean
4ef6d44493c2b377831fe27644b32bbe763471cb BuchstabSwitchingK2/Certificates/Data.lean
b4885f352c9d858f12ba1888a34b8d3c51fed636 BuchstabSwitchingK2/Core/ShiftedPrimesK2/ChenPinch.lean
9abc4614f70a6de7d8bbbf84fb87814f0c446eaa BuchstabSwitchingK2/External/MultiplicativeBounds/SlabSieveEnclosure.lean
cde8457ad8f18c5d28d30bd0d77025ed00f5e8be BuchstabSwitchingK2/External/LinearSieve/AsymptoticRayEnclosure.lean
307caa429650c3c18fe5f235a206bbcbbf75c449 BuchstabSwitchingK2/Sieve/ChenSwitching/Soundness.lean
807f619864823d9e5320fc1521a5a953d7142d81 BuchstabSwitchingK2/Sieve/ChenSwitching/Lemma21Hook.lean
b63efe029f741e275455706349b46a7520df97ff BuchstabSwitchingK2/Sieve/ChenSwitching/Defs.lean
1cd72ad71ed09f085a00e5a6f2a783e84f8f2443 BuchstabSwitchingK2/Certificates/Types.lean
67d9459ecf4e8eb1877ed1c0e50d94a2a3a850c8 lakefile.toml
e35fe7924ab15968fdcebd3ad0d5be5d4a275482 lake-manifest.json
00f848359b1cdaf7c12cd6b7acc5b4364752e154 lean-toolchain
"""
for line in manifest.strip().splitlines():
    sha,name=line.split()
    Path(name).parent.mkdir(exist_ok=True,parents=True)
    subprocess.run(['curl','-fsSL','--retry','3',base+name,'-o',name],check=True)
    if subprocess.check_output(['git','hash-object',name],text=True).strip()!=sha:
        raise ValueError(name)
PY
 lake exe cache get
 lake build BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgressionBounds)
# Obtain absolute import paths before changing working directory.
LP="$(cd "$T/combined"; lake env printenv LEAN_PATH | python3 -c 'import sys,os; print(":".join(os.path.abspath(p) for p in sys.stdin.read().strip().split(":") if p))')"
export LEAN_PATH="$T:$T/provider/.lake/build/lib/lean:$T/k2/.lake/build/lib/lean:$T/combined/.lake/build/lib/lean:$LP"
cp lean-toolchain "$T/"
cd "$T"
```

Save the three following code blocks in that scratch directory.

### Join904.lean

```lean
import Yamamura.Research.GlobalReduction
import Yamamura.Research.AlternateCutoff

namespace Yamamura.Research.QuadWindow
open GlobalReduction

theorem noWitness {n : ℕ} (h : GlobalReduction.NonsquareResidual n) :
    ¬ FirstBand n := by
  obtain ⟨_,_,_,_,_,h1,_⟩ := h
  rintro ⟨p,hp,hl,hu,hns⟩
  exact hns ((h1 p 1 hp le_rfl (by simpa using hu.le) (by rw [pow_one];omega)).2
    (EffectiveGrhNonsquare.not_dvd_of_gt_half_lt hp hl hu))

theorem finite_131071 {n : ℕ} (hn : 0 < n) (hu : n < 131072) : Symmetric n := by
  by_cases hl : n < 53667
  · exact symmetric_below hn hl
  by_cases hs : IsSquare n
  · obtain ⟨m, hm⟩ := hs
    rw [← pow_two] at hm
    subst n
    rcases Nat.even_or_odd m with he | ho
    · exact symmetric_even_square (by nlinarith) he
    exact OddSquare.symmetric_prefix (by nlinarith) (by nlinarith) (Nat.odd_iff.mp ho)
  apply symmetric_nonsquare_outside hn hs
  intro hr
  exact noWitness hr (finite_band_131071 hu hr.2.1 hr.2.2.1 hs)

theorem no_residual_of_beta (h : BetaEstimate) {n : ℕ} :
    ¬ GlobalReduction.NonsquareResidual n :=
  fun hr => noWitness hr (all_firstBand_of_beta h hr.2.1 hr.2.2.2.1)

theorem nonodd_of_beta (h : BetaEstimate) {n : ℕ} (hn : 0 < n)
    (hex : ∀ m : ℕ, 3 ≤ m → m % 2 = 1 → n ≠ m^2) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  by_cases hl : n < 131072
  · exact finite_131071 hn hl
  by_cases hs : IsSquare n
  · obtain ⟨m, hm⟩ := hs
    rw [← pow_two] at hm
    subst n
    rcases Nat.even_or_odd m with he | ho
    · exact symmetric_even_square (by nlinarith) he
    exact (hex m (by nlinarith) (Nat.odd_iff.mp ho) rfl).elim
  exact symmetric_nonsquare_outside hn hs (no_residual_of_beta h)

theorem conjecture_iff_of_beta (h : BetaEstimate) :
    Yamamura.conjecture ↔
    ∀ m : ℕ, OddSquare.Residual m → ¬ IsSquare (truncatedLog (m^2)).discr := by
  rw [GlobalReduction.conjecture_iff_residuals]
  exact ⟨And.right,fun hh => ⟨fun _ hr => (no_residual_of_beta h hr).elim,hh⟩⟩

end Yamamura.Research.QuadWindow

#print axioms Yamamura.Research.QuadWindow.finite_131071
#print axioms Yamamura.Research.QuadWindow.conjecture_iff_of_beta
```

### Provider909.lean

```lean
import Yamamura.Research.QuadWindow
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgressionBounds

/-! # From the K2 all-x smoothed formulas to the exact fixed target.

External package: Visio-Vanitas/buchstab-switching, directory k2,
commit 9ec62da6f397948f98a60e16ab9a62d982e5eaa2.
Only the ordinary quadratic-kernel estimates and their proof dependencies are needed.
Neither a Chen theorem, nor the global progression estimates, nor a finite sieve certificate
is assumed. The two unsmoothed estimates of #223 and #252 are not used.
-/

namespace Yamamura.Research.QuadWindow
open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.SmoothExplicitFormula
open Finset Real EffectiveQuadraticConsumer
open scoped ArithmeticFunction.vonMangoldt

theorem delta_identity (d : ℕ) (hd : 1 < d) (x : ℝ) :
    (Delta d x : ℂ) = (smoothedPsiAll ordQuadKernel x : ℂ) -
      smoothedPsiChar ordQuadKernel x (jacobiCharacter d hd) := by
  unfold Delta smoothedPsiAll smoothedPsiChar
  rw [Complex.ofReal_sum, Complex.ofReal_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [jacobiCharacter_natCast]
  change (((1 - (jacobiSym (k : ℤ) d : ℝ)) * Λ k * Q (k / x) : ℝ) : ℂ) =
    ((Λ k * Q (k / x) : ℝ) : ℂ) -
      ((Λ k * Q (k / x) : ℝ) : ℂ) * (jacobiSym (k : ℤ) d : ℂ)
  push_cast
  ring

/-- Explicit pure-GRH estimate. No restriction d ≤ √x is used. -/
theorem beta_of_grh (hGRH : CitedPremises.UpstreamGRHPremise) : BetaEstimate := by
  intro d hd hf h4 x hx
  let : NeZero d := ⟨by omega⟩
  let χ := jacobiCharacter d hd
  have hprim : χ.IsPrimitive := jacobiCharacter_isPrimitive hd hf (Nat.odd_iff.mpr (by omega))
  have hχ : χ ≠ 1 := by
    intro h
    have hcond := (DirichletCharacter.isPrimitive_def χ).mp hprim
    rw [h, DirichletCharacter.conductor_one] at hcond
    omega
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  have hprimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hx' : 0 < x := by linarith
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hlog := Real.log_nonneg hd'.le
  obtain ⟨A,hA,hz⟩ := abs_smoothedPsiAll_ordQuad_sub_sixth_le_zeroSum hRH hx'
    (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨B,hB,hc⟩ := norm_smoothedPsiChar_ordQuad_le_zeroSum χ hprim hχ hprimLine hx'
    (show (0:ℝ) < 1/4 by norm_num)
  have ha := mul_le_mul_of_nonneg_right (quad_zero_sum_bound_zeta hRH A hA) (sqrt_nonneg x)
  have hb := mul_le_mul_of_nonneg_right (quad_zero_sum_bound_primitive χ hprim hχ hprimLine B hB)
    (sqrt_nonneg x)
  have hr : x ^ (-(1/4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have hrl := mul_le_mul_of_nonneg_left hr (show 0 ≤ log d + 70 by linarith)
  have hif : (if χ (-1) = 1 then (1/2 : ℝ) else 0) ≤ 1/2 := by split <;> norm_num
  have htri : |Delta d x - x/6| ≤ |smoothedPsiAll ordQuadKernel x - x/6| +
      ‖smoothedPsiChar ordQuadKernel x χ‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, delta_identity d hd,
      sub_right_comm, ← Complex.ofReal_sub]
    exact (norm_sub_le _ _).trans_eq (by rw [Complex.norm_real,Real.norm_eq_abs])
  have hsl := mul_nonneg hlog (sqrt_nonneg x)
  linarith only [htri,hz,hc,ha,hb,hr,hrl,hif,hsl,sqrt_nonneg x]

theorem all_firstBand_of_grh (h : CitedPremises.UpstreamGRHPremise)
    {n : ℕ} (h4 : n % 4 = 1) (hns : ¬ IsSquare n) : FirstBand n :=
  all_firstBand_of_beta (beta_of_grh h) h4 hns

end Yamamura.Research.QuadWindow

#print axioms Yamamura.Research.QuadWindow.all_firstBand_of_grh
```

### Cross904.lean

```lean
import Join904
import Provider909
import Statements

namespace Yamamura.Research.QuadWindow

theorem identical : DirichletLNonvanishingRightOfHalf =
    BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise := rfl

theorem nonodd_of_258 (h : DirichletLNonvanishingRightOfHalf)
    {n : ℕ} (hn : 0 < n) (hex : ∀ m : ℕ, 3 ≤ m → m % 2 = 1 → n ≠ m^2) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) :=
  nonodd_of_beta (beta_of_grh h) hn hex

theorem conjecture_iff_of_258 (h : DirichletLNonvanishingRightOfHalf) :
    Yamamura.conjecture ↔
    ∀ m : ℕ, OddSquare.Residual m → ¬ IsSquare (truncatedLog (m^2)).discr :=
  conjecture_iff_of_beta (beta_of_grh h)

end Yamamura.Research.QuadWindow

#print axioms Yamamura.Research.QuadWindow.nonodd_of_258
#print axioms Yamamura.Research.QuadWindow.conjecture_iff_of_258
```

The two estimates used here are ordinary real/complex weighted sums. The
primitive-character and zeta zero-sum bounds and smoothed error inequalities
apply at the needed scales; no unproved unsmoothed inequalities are substituted.
The input in the last test is the proposition from the pinned Statements file;
the equality with the K2 premise is definitional.

```bash
for f in Join904 Provider909 Cross904; do
  lean -DautoImplicit=false -DwarningAsError=true -o "$f.olean" "$f.lean"
  leanchecker --verbose "$f"
done
```

The conditional conclusion is not an assumption-free proof. To attempt the
separate, much more expensive #258 provider verification on a large-memory
machine, build `Main` in the provider package, run its `scripts/PrintAxioms.lean`
and `lake env leanchecker --fresh Main`, then separately verify the external
K2 closure. The relevant proposed supplier in #258 is
`LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf`.
The provider and dependency-boundary review are still needed; a successful
conditional test does not imply either. Even after that, the current odd-square
residual in #870 and #871 remains a distinct mathematical obligation.
