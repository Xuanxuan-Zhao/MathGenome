import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.DavidJourneT1
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.CancellativeL2
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.T1Necessity
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Paraproducts.Paraproduct
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.StandardKernels
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.CancellativeL2
/-! # Proof of the David–Journé criterion conditional on the two-cancellation case -/

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace FourierAN06.Testing

open Specs.AN06.SingularIntegrals
open Specs.FourierAN06.Testing (DavidJourneTests cancellativeL2ExtensionType
  cubeBMOENormValue davidJourneT1Type davidJourneT1ConsequencesType testToL2)
open Specs.FourierAN06.Paraproducts (IsAveragingBump Kernels Symbol)

open private pairing_zeroDiagonal integrable_kernel_pairing from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ConstantTests
open private adjoint_realizes from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.T1Necessity

noncomputable section

variable {d : ℕ}

private theorem exists_paraproduct_kernels (hd : 0 < d) : Nonempty (Kernels d) := by
  obtain ⟨ψ, Φ, hψΦ⟩ := Reproducing.exists_reproducing_pair d hd
  let bump : ContDiffBump (0 : Euclidean d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : Euclidean d → ℂ := fun x => (bump.normed volume x : ℂ)
  have hφsupp : tsupport φ ⊆ Metric.closedBall 0 1 := by
    have h : tsupport φ = tsupport (bump.normed volume) := by
      unfold tsupport
      congr 1
      ext x
      simp [Function.mem_support, φ]
    rw [h, bump.tsupport_normed_eq (μ := volume)]
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall (0 : Euclidean d) 1).of_isClosed_subset isClosed_closure hφsupp
  let H := hφc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bump.contDiff_normed)
  have hH : IsAveragingBump H := by
    refine ⟨fun x => Complex.ofReal_im _, hφsupp, ?_⟩
    change (∫ x, (bump.normed volume x : ℂ) ∂volume) = 1
    rw [integral_complex_ofReal, bump.integral_normed (μ := volume), Complex.ofReal_one]
  exact ⟨⟨hd, ψ, Φ, H, hψΦ, hH⟩⟩

private def subtractTestForms (T U : TestForm d) : TestForm d where
  toFun f g := T f g - U f g
  add_left := by
    intro f₁ f₂ g
    rw [T.add_left, U.add_left]
    abel
  smul_left := by
    intro c f g
    rw [T.smul_left, U.smul_left, mul_sub]
  add_right := by
    intro f g₁ g₂
    rw [T.add_right, U.add_right]
    abel
  smul_right := by
    intro c f g
    rw [T.smul_right, U.smul_right, mul_sub]
  continuous_left g := (T.continuous_left g).sub (U.continuous_left g)
  continuous_right f := (T.continuous_right f).sub (U.continuous_right f)

private theorem weakBoundedness_sub {T U : TestForm d}
    (hT : WeakBoundedness T) (hU : WeakBoundedness U) :
    WeakBoundedness (subtractTestForms T U) := by
  obtain ⟨N, hN, A, hA⟩ := hT
  obtain ⟨M, _, B, hB⟩ := hU
  refine ⟨max N M, hN.trans (le_max_left ..), A + B, ?_⟩
  intro x r hr f g hf hg
  have restrictOrder {j : ℕ} (hj : j ≤ max N M) {u : Test d}
      (hu : NormalizedTest (max N M) x r u) : NormalizedTest j x r u :=
    ⟨hu.1, fun β hβ => hu.2 β (hβ.trans hj)⟩
  have hTf := hA x r hr f g (restrictOrder (le_max_left ..) hf)
    (restrictOrder (le_max_left ..) hg)
  have hUf := hB x r hr f g (restrictOrder (le_max_right ..) hf)
    (restrictOrder (le_max_right ..) hg)
  change ‖T f g - U f g‖ ≤ ((A + B : ℝ≥0) : ℝ) * r ^ d
  rw [NNReal.coe_add, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hTf hUf)

private theorem kernelPairing_sub (T U : StandardKernelForm d) {f g : Test d}
    (hsep : SeparatedSupports f g) :
    kernelPairing (fun x y => T.kernel x y - U.kernel x y) f g =
      kernelPairing T.kernel f g - kernelPairing U.kernel f g := by
  rw [pairing_zeroDiagonal T hsep, pairing_zeroDiagonal U hsep]
  change (∫ x, ∫ y, (T.kernel x y - U.kernel x y) * f y * star (g x)) =
    (∫ x, ∫ y, zeroDiagonal T.kernel x y * f y * star (g x)) -
    (∫ x, ∫ y, zeroDiagonal U.kernel x y * f y * star (g x))
  let F := fun z : Euclidean d × Euclidean d =>
    zeroDiagonal T.kernel z.1 z.2 * f z.2 * star (g z.1)
  let G := fun z : Euclidean d × Euclidean d =>
    zeroDiagonal U.kernel z.1 z.2 * f z.2 * star (g z.1)
  have hF : Integrable F (volume.prod volume) := integrable_kernel_pairing T hsep
  have hG : Integrable G (volume.prod volume) := integrable_kernel_pairing U hsep
  change _ = (∫ x, ∫ y, F (x, y)) - (∫ x, ∫ y, G (x, y))
  rw [← integral_prod F hF, ← integral_prod G hG, ← integral_sub' hF hG,
    integral_prod _ (hF.sub hG)]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  by_cases hxy : x = y
  · subst y
    by_cases hf : f x = 0
    · simp [F, G, hf]
    · have hg : g x = 0 := by
        by_contra hne
        exact Set.disjoint_left.mp hsep (subset_tsupport _ hf) (subset_tsupport _ hne)
      simp [F, G, hg]
  · simp [F, G, zeroDiagonal, hxy, sub_mul]

-- All displacements in the regularity estimates have ratio at most one.
private theorem holderBound_mono {a r α β A : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (har : a ≤ r)
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hA : 0 ≤ A) :
    A * a ^ β / r ^ ((d : ℝ) + β) ≤ A * a ^ α / r ^ ((d : ℝ) + α) := by
  have h := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg ha hr.le)
    ((div_le_one hr).mpr har) hα hαβ
  have hrearrange (s : ℝ) :
      A * a ^ s / r ^ ((d : ℝ) + s) = (A / r ^ (d : ℝ)) * (a / r) ^ s := by
    rw [Real.rpow_add hr, Real.div_rpow ha hr.le]
    ring
  rw [hrearrange β, hrearrange α]
  exact mul_le_mul_of_nonneg_left h (div_nonneg hA (Real.rpow_nonneg hr.le _))

private def subtractStandardForms (T U : StandardKernelForm d) (hα : T.α ≤ U.α) :
    StandardKernelForm d where
  toTestForm := subtractTestForms T.toTestForm U.toTestForm
  dimension_pos := T.dimension_pos
  kernel x y := T.kernel x y - U.kernel x y
  α := T.α
  kernelConstant := T.kernelConstant + U.kernelConstant
  alpha_pos := T.alpha_pos
  alpha_le_one := T.alpha_le_one
  measurable := T.measurable.sub U.measurable
  size := by
    intro x y hxy
    rw [NNReal.coe_add, add_div]
    exact (norm_sub_le _ _).trans (add_le_add (T.size x y hxy) (U.size x y hxy))
  firstRegularity := by
    intro x y x' hxy hdist
    rw [NNReal.coe_add, add_mul, add_div, sub_sub_sub_comm]
    have hU := (U.firstRegularity x y x' hxy hdist).trans <|
      holderBound_mono (d := d) (norm_nonneg _) (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
        (by linarith [norm_nonneg (x - x')]) T.alpha_pos.le hα U.kernelConstant.coe_nonneg
    exact (norm_sub_le _ _).trans (add_le_add (T.firstRegularity x y x' hxy hdist) hU)
  secondRegularity := by
    intro x y y' hxy hdist
    rw [NNReal.coe_add, add_mul, add_div, sub_sub_sub_comm]
    have hU := (U.secondRegularity x y y' hxy hdist).trans <|
      holderBound_mono (d := d) (norm_nonneg _) (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
        (by linarith [norm_nonneg (y - y')]) T.alpha_pos.le hα U.kernelConstant.coe_nonneg
    exact (norm_sub_le _ _).trans (add_le_add (T.secondRegularity x y y' hxy hdist) hU)
  representation := by
    intro f g hsep
    change T f g - U f g = _
    rw [T.representation f g hsep, U.representation f g hsep]
    exact (kernelPairing_sub T U hsep).symm

/-- The testing criterion follows from the cancellative realization and bounded paraproducts. -/
theorem davidJourneT1_conditional
    (extendCancellative : cancellativeL2ExtensionType) : davidJourneT1Type := by
  intro d T
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨weakBoundednessOfL2Realization T.toTestForm S hS, bmoOfL2Realization T S hS⟩
  · rintro ⟨hT, ⟨b, hb, hBMO_b⟩, ⟨c, hc, hBMO_c⟩⟩
    obtain ⟨K⟩ := exists_paraproduct_kernels T.dimension_pos
    obtain ⟨_, _, hPara⟩ := FourierAN06.Paraproducts.bmoParaproduct K
    let bSymbol : Symbol d := ⟨b, hb.1⟩
    let cSymbol : Symbol d := ⟨c, hc.1⟩
    obtain ⟨B, U, _, _, hBU, hUα, _, _, hU, hUlim⟩ := hPara bSymbol hBMO_b
    obtain ⟨C, V, _, _, hCV, hVα, _, _, _, hVlim⟩ := hPara cSymbol hBMO_c
    have hB : IsL2Realization U.toTestForm B := fun f g => (hBU f g).1
    have hC : IsL2Realization V.toTestForm C := fun f g => (hCV f g).1
    let Vadj := standardKernelAdjoint V
    have hCadj : IsL2Realization Vadj.toTestForm (ContinuousLinearMap.adjoint C) :=
      adjoint_realizes hC
    let TU := subtractStandardForms T U (by rw [hUα]; exact T.alpha_le_one)
    let W := subtractStandardForms TU Vadj (show T.α ≤ V.α by rw [hVα]; exact T.alpha_le_one)
    have hW : WeakBoundedness W.toTestForm :=
      weakBoundedness_sub (weakBoundedness_sub hT hU)
        (weakBoundednessOfL2Realization Vadj.toTestForm _ hCadj)
    let χ := referenceCutoff d
    have hWleft (g : meanZeroTests d) : constantTestAction W.toTestForm g = 0 := by
      have hTg := (constantTestLimits T χ g).1
      rw [hb.2 g] at hTg
      have hlim := Tendsto.sub (Tendsto.sub hTg (hUlim χ g).1) (hVlim χ g).2
      refine tendsto_nhds_unique (constantTestLimits W χ g).1 ?_
      change Tendsto (fun R =>
          T (scaleCutoff χ R) g.val - U (scaleCutoff χ R) g.val -
            star (V g.val (scaleCutoff χ R))) atTop (nhds 0)
      simpa only [bSymbol, sub_self, sub_zero] using! hlim
    have hWright (g : meanZeroTests d) : adjointConstantTestAction W.toTestForm g = 0 := by
      have hTg := (constantTestLimits T χ g).2
      have hg : Specs.FourierAN06.Testing.adjointConstantTestAction T.toTestForm g =
          ∫ x, c x * star (g.val x) := hc.2 g
      rw [hg] at hTg
      have hlim := Tendsto.sub (Tendsto.sub hTg (hUlim χ g).2) (hVlim χ g).1
      refine tendsto_nhds_unique (constantTestLimits W χ g).2 ?_
      have hlim' : Tendsto (fun R =>
          (star (T g.val (scaleCutoff χ R)) - star (U g.val (scaleCutoff χ R))) -
            V (scaleCutoff χ R) g.val) atTop (nhds 0) := by
        simpa only [cSymbol, sub_zero, sub_self] using! hlim
      refine hlim'.congr (fun R => ?_)
      change _ = star ((T g.val (scaleCutoff χ R) - U g.val (scaleCutoff χ R)) -
        star (V (scaleCutoff χ R) g.val))
      rw [star_sub, star_sub, star_star]
    obtain ⟨A, hA, _⟩ := extendCancellative W hW hWleft hWright
    refine ⟨A + B + ContinuousLinearMap.adjoint C, fun f g => ?_⟩
    change T f g = ⟪testToL2 g, (A + B + ContinuousLinearMap.adjoint C) (testToL2 f)⟫_ℂ
    simp only [add_apply, inner_add_right]
    have hAf : ⟪testToL2 g, A (testToL2 f)⟫_ℂ = W f g := hA f g
    rw [hAf, ← hB f g, ← hCadj f g]
    change T f g = (T f g - U f g - Vadj f g) + U f g + Vadj f g
    abel

/-- Apply the standard-kernel theorem to the original kernel and its realized operator. -/
theorem davidJourneT1Consequences_conditional
    (extendCancellative : cancellativeL2ExtensionType) : davidJourneT1ConsequencesType := by
  obtain ⟨C₁, C, hStandard⟩ := AN06.SingularIntegrals.standard_kernel_theorem
  refine ⟨C₁, C, ?_⟩
  intro d T hT
  obtain ⟨S, hS⟩ := (davidJourneT1_conditional extendCancellative T).mpr hT
  have hK : StandardKernel S T.kernel T.α T.kernelConstant :=
    ⟨T.measurable, offSupportOfL2Realization T S hS, T.alpha_pos, T.alpha_le_one,
      T.size, T.firstRegularity, T.secondRegularity⟩
  exact ⟨S, hS, hK, hStandard d T.dimension_pos S T.kernel T.α T.kernelConstant hK⟩

end

end FourierAN06.Testing

theorem _root_.«FourierAN06».«Testing».«davidJourneT1» : _root_.«Specs».«FourierAN06».«Testing».«davidJourneT1Type» :=
  @_root_.«FourierAN06».«Testing».«davidJourneT1_conditional» (@_root_.«FourierAN06».«Testing».«cancellativeL2Extension»)
theorem _root_.«FourierAN06».«Testing».«davidJourneT1Consequences» : _root_.«Specs».«FourierAN06».«Testing».«davidJourneT1ConsequencesType» :=
  @_root_.«FourierAN06».«Testing».«davidJourneT1Consequences_conditional» (@_root_.«FourierAN06».«Testing».«cancellativeL2Extension»)
