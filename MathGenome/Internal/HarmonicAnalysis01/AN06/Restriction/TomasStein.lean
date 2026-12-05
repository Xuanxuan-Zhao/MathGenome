import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.TomasStein
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.SphereBound
import MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.SphereSharpness
import Mathlib.Analysis.Normed.Operator.Extend

import MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.SphereBound
open MeasureTheory
open scoped ENNReal NNReal

namespace AN06.Restriction.TomasStein

open Specs.AN06.Fourier (Euclidean Schwartz)
open Specs.AN06.Restriction.TomasStein
open Specs.AN06.Restriction.SphereBound (restrictionBoundType)

/-- The range of spherical restriction, conditional on the sufficient bound. -/
theorem restriction_range_conditional (hbound : restrictionBoundType) : restrictionRangeType := by
  intro n hn p hp
  constructor
  · intro hestimate
    by_contra! habove
    apply sphere_restriction_sharpness n hn p habove
    obtain ⟨C, hC, hestimate⟩ := hestimate
    let c : ℝ≥0 := ⟨C, hC.le⟩
    refine ⟨c, fun F => ?_⟩
    obtain ⟨hmem, hnorm⟩ := hestimate F
    change eLpNorm (fourierOnSphere F) 2 (surfaceMeasure n) ≤
      (c : ℝ≥0∞) * eLpNorm (F : Euclidean n → ℂ) p volume
    have hfinite : (c : ℝ≥0∞) * eLpNorm (F : Euclidean n → ℂ) p volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (F.memLp p volume).eLpNorm_ne_top
    apply (ENNReal.toReal_le_toReal hmem.eLpNorm_ne_top hfinite).mp
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    exact hnorm
  · exact hbound n hn p hp

private noncomputable def schwartzRestriction (n : ℕ)
    (hmem : ∀ F : Schwartz n, MemLp (fourierOnSphere F) 2 (surfaceMeasure n)) :
    Schwartz n →ₗ[ℂ] Lp ℂ 2 (surfaceMeasure n) where
  toFun F := (hmem F).toLp (fourierOnSphere F)
  map_add' F G := by
    apply Lp.ext
    filter_upwards [(hmem (F + G)).coeFn_toLp, (hmem F).coeFn_toLp, (hmem G).coeFn_toLp,
      Lp.coeFn_add ((hmem F).toLp _) ((hmem G).toLp _)] with ω hsum hF hG hadd
    rw [hadd, Pi.add_apply, hsum, hF, hG]
    exact congrArg (fun H : Schwartz n => H ω.val) (FourierTransform.fourier_add F G)
  map_smul' c F := by
    change (hmem (c • F)).toLp (fourierOnSphere (c • F)) =
      c • (hmem F).toLp (fourierOnSphere F)
    apply Lp.ext
    filter_upwards [(hmem (c • F)).coeFn_toLp, (hmem F).coeFn_toLp,
      Lp.coeFn_smul c ((hmem F).toLp _)] with ω hscaled hF hsmul
    rw [hsmul, Pi.smul_apply, hscaled, hF]
    exact congrArg (fun H : Schwartz n => H ω.val) (FourierTransform.fourier_smul c F)

/-- The unique `Lᵖ` to `L²(σ)` extension, conditional on the Schwartz estimate. -/
theorem restriction_extension_conditional (hbound : restrictionBoundType) :
    restrictionExtensionType := by
  intro n hn p hp hpEnd
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨C, _, hC⟩ := hbound n hn p hp hpEnd
  let hmem (F : Schwartz n) := (hC F).1
  let R := schwartzRestriction n hmem
  let e := (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure (Euclidean n))).toLinearMap
  have hpFinite : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpEnd
  have hdense : DenseRange e := SchwartzMap.denseRange_toLpCLM hpFinite
  have hnorm (F : Schwartz n) : ‖R F‖ ≤ C * ‖e F‖ := by
    calc
      ‖R F‖ = (eLpNorm (fourierOnSphere F) 2 (surfaceMeasure n)).toReal :=
        Lp.norm_toLp _ (hmem F)
      _ ≤ C * (eLpNorm (F : Euclidean n → ℂ) p volume).toReal := (hC F).2
      _ = C * ‖e F‖ := congrArg (C * ·) SchwartzMap.norm_toLp.symm
  refine ⟨R.extendOfNorm e, ?_, ?_⟩
  · intro F
    change (R.extendOfNorm e (e F) : UnitSphere n → ℂ) =ᵐ[surfaceMeasure n] fourierOnSphere F
    rw [LinearMap.extendOfNorm_eq hdense ⟨C, hnorm⟩ F]
    exact (hmem F).coeFn_toLp
  · intro T hT
    symm
    apply LinearMap.extendOfNorm_unique hdense C hnorm
    ext F : 1
    exact Lp.ext ((hT F).trans (hmem F).coeFn_toLp.symm)

end AN06.Restriction.TomasStein

theorem _root_.«AN06».«Restriction».«TomasStein».«restriction_extension» : _root_.«Specs».«AN06».«Restriction».«TomasStein».«restrictionExtensionType» :=
  @_root_.«AN06».«Restriction».«TomasStein».«restriction_extension_conditional» (@_root_.«AN06».«Restriction».«SphereBound».«restriction_bound»)
theorem _root_.«AN06».«Restriction».«TomasStein».«restriction_range» : _root_.«Specs».«AN06».«Restriction».«TomasStein».«restrictionRangeType» :=
  @_root_.«AN06».«Restriction».«TomasStein».«restriction_range_conditional» (@_root_.«AN06».«Restriction».«SphereBound».«restriction_bound»)
