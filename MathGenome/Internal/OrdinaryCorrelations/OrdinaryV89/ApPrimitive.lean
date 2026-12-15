import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPrimitive
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

namespace OrdinaryV89.ApPrimitive

theorem triangleIntegralZero : ApPrimitiveSpec.triangleIntegralZero := by
  intro U f a b c hU hf htriangle
  let T : Set ℂ := convexHull ℝ {a, b, c}
  let L : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1
  let ω : ℂ → ℂ →L[ℂ] ℂ := fun z ↦ L (f z)
  let dω : ℂ → ℂ →L[ℝ] ℂ →L[ℂ] ℂ :=
    fun z ↦ (L ∘L (1 : ℂ →L[ℂ] ℂ).smulRight (deriv f z)).restrictScalars ℝ
  have hω : ∀ z ∈ T, HasFDerivWithinAt ω (dω z) T z := by
    intro z hz
    have hdz := (hf.differentiableAt (hU.mem_nhds (htriangle hz))).hasDerivAt
    exact (L.hasFDerivAt.comp z hdz.hasFDerivAt).restrictScalars ℝ |>.hasFDerivWithinAt
  have hsymm : ∀ z ∈ T, ∀ u ∈ tangentConeAt ℝ T z, ∀ v ∈ tangentConeAt ℝ T z,
      dω z u v = dω z v u := by
    intro z _ u _ v _
    change v * (u * deriv f z) = u * (v * deriv f z)
    rw [mul_left_comm]
  have hadd : curveIntegral ω (Path.segment a b) + curveIntegral ω (Path.segment b c) =
      curveIntegral ω (Path.segment a c) :=
    (convex_convexHull ℝ _).curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
      hω hsymm
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
  change curveIntegral ω (Path.segment a b) + curveIntegral ω (Path.segment b c) +
    curveIntegral ω (Path.segment c a) = 0
  rw [hadd, ← Path.segment_symm a c, curveIntegral_symm, add_neg_cancel]

theorem primitiveOnBall : ApPrimitiveSpec.primitiveOnBall := by
  intro U f c r _ hf hball
  exact (hf.mono hball).isExactOn_ball

end OrdinaryV89.ApPrimitive
