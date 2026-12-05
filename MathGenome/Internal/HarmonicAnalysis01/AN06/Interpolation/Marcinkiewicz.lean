import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Marcinkiewicz
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.MarcinkiewiczCore
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open MeasureTheory
open scoped ENNReal NNReal

universe u v w

namespace AN06.Interpolation

theorem marcinkiewicz : MarcinkiewiczSpec.SumBound.{u,v,w} :=
  marcinkiewicz_sum

theorem marcinkiewicz_linear_extension : MarcinkiewiczSpec.DenseDomainExtension.{u,v,w} := by
  intro p₀ p₁ p C₀ C₁ hp₀ h₀ h₁
  let _ : Fact (1 ≤ p) := ⟨hp₀.trans h₀.le⟩
  obtain ⟨K, hK⟩ := marcinkiewicz_initial.{u,v,w} p₀ p₁ p C₀ C₁ hp₀ h₀ h₁
  refine ⟨K, ?_⟩
  intro X Y 𝕜 _ _ _ μ ν D T hDense hStable hEndpoint₀ hEndpoint₁
  have hEstimate := hK μ ν D T hStable hEndpoint₀ hEndpoint₁
  -- The image already is an a.e. class. The estimate places it in Lp.
  let U : D →ₗ[𝕜] Lp 𝕜 p ν :=
    { toFun := fun f => ⟨T f, (hEstimate f).1.eLpNorm_lt_top⟩
      map_add' := fun f g => Subtype.ext (T.map_add f g)
      map_smul' := fun c f => Subtype.ext (T.map_smul c f) }
  have hBound (f : D) : ‖U f‖ ≤ (K : ℝ) * ‖D.subtype f‖ := by
    change (eLpNorm (T f : Y → 𝕜) p ν).toReal ≤
      (K : ℝ) * (eLpNorm (f.1 : X → 𝕜) p μ).toReal
    have hFinite : (K : ℝ≥0∞) * eLpNorm (f.1 : X → 𝕜) p μ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp f.1).eLpNorm_ne_top
    have h := ENNReal.toReal_mono hFinite (hEstimate f).2
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using h
  have hRange : DenseRange D.subtype := hDense.denseRange_val
  let S := U.extendOfNorm D.subtype
  have hAgree (f : D) : S f.1 = U f :=
    LinearMap.extendOfNorm_eq hRange ⟨(K : ℝ), hBound⟩ f
  refine ⟨S, LinearMap.opNorm_extendOfNorm_le hRange K.2 hBound, ?_, ?_⟩
  · intro f
    rw [hAgree f]
    exact Filter.EventuallyEq.rfl
  · intro S' hS'
    have hComp : S'.toLinearMap.comp D.subtype = U := by
      apply LinearMap.ext
      intro f
      exact Lp.ext (hS' f)
    exact (LinearMap.extendOfNorm_unique hRange (K : ℝ) hBound S' hComp).symm

end AN06.Interpolation
