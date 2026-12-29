import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.PowerBounds
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C04_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C06_06

open SingleVariableAnalysis Set

namespace FourVolumes.AN01

private theorem interiorSum (a : ℕ → ℝ) (c : ℝ) :
    ∃ f : ℝ → ℝ, ∀ x, ENNReal.ofReal |x-c| < realPowerSeriesRadius a →
      RealPowerSeriesHasSum a c x (f x) := by
  classical
  have h (x : ℝ) : ∃ s, ENNReal.ofReal |x-c| < realPowerSeriesRadius a →
      RealPowerSeriesHasSum a c x s := by
    by_cases hx : ENNReal.ofReal |x-c| < realPowerSeriesRadius a
    · obtain ⟨s, hs⟩ := real_absolute_converges (realPowerSeriesTerm a c x)
        (powerSeries_interior_absolute a c x hx)
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h' => (hx h').elim⟩
  exact ⟨fun x => (h x).choose, fun x => (h x).choose_spec⟩

private theorem primitiveUnique {f g G : ℝ → ℝ} {c : ℝ} {R : ENNReal}
    (hg : ∀ y, ENNReal.ofReal |y-c| < R → HasDerivAt g (f y) y)
    (hG : ∀ y, ENNReal.ofReal |y-c| < R → HasDerivAt G (f y) y)
    (gc : g c = 0) (Gc : G c = 0) (x : ℝ) (hx : ENNReal.ofReal |x-c| < R) :
    G x = g x := by
  by_cases he : x = c
  · rw [he, gc, Gc]
  let r := |x-c|
  have hr : 0 < r := abs_pos.mpr (sub_ne_zero.mpr he)
  have hd (y : ℝ) (hy : y ∈ Icc (c-r) (c+r)) : HasDerivAt (G - g) 0 y := by
    have hb : |y-c| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hi := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hb) hx
    simpa only [sub_self] using (hG y hi).sub (hg y hi)
  have hxc : x ∈ Icc (c-r) (c+r) := by
    have h : -r ≤ x-c ∧ x-c ≤ r := abs_le.mp le_rfl
    constructor <;> linarith
  have hcc : c ∈ Icc (c-r) (c+r) := by constructor <;> linarith
  have h := incrementBound (G - g) (c-r) (c+r) (by linarith)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (Ioo_subset_Icc_self hy)).differentiableAt)
    0 (fun y hy => by rw [(hd y (Ioo_subset_Icc_self hy)).deriv, abs_zero])
    c hcc x hxc
  simpa [Pi.sub_apply, gc, Gc, sub_eq_zero] using h

theorem powerSeriesRadiusAndCalculus : Specs.FourVolumes.AN01.powerSeriesRadiusAndCalculus := by
  refine ⟨powerSeries_center, powerSeries_interior_absolute, powerSeries_exterior_diverges,
    powerSeries_uniform, formalDerivative_uniform, fun a =>
    ⟨real_powerSeries_derivative_radius a, real_powerSeries_primitive_radius a, ?_⟩⟩
  intro c hR
  obtain ⟨f, hf⟩ := interiorSum a c
  obtain ⟨g, hg'⟩ := interiorSum (realPrimitiveCoefficients a) c
  rw [real_powerSeries_primitive_radius] at hg'
  have gc : g c = 0 := real_series_sum_unique
    (realPowerSeriesTerm (realPrimitiveCoefficients a) c c) _ _
    (hg' c (by simpa using hR)) (powerSeries_center (realPrimitiveCoefficients a) c).1
  have hd : ∀ x, ENNReal.ofReal |x-c| < realPowerSeriesRadius a → HasDerivAt g (f x) x :=
    real_powerSeries_primitive_derivative a c f g hf hg'
  refine ⟨f, g, hf, real_powerSeries_all_derivatives a c f hf, gc, ?_,
    fun G Gc hG => primitiveUnique hd hG gc Gc⟩
  intro x hx
  refine ⟨?_, hd x hx⟩
  have ht := PowerSeriesIntegration.real_tail_hasSum
    (b := realPowerSeriesTerm (realPrimitiveCoefficients a) c x) (S := g x) (hg' x hx)
  simpa [realPowerSeriesTerm, realPrimitiveCoefficients, div_mul_eq_mul_div] using ht

end FourVolumes.AN01
