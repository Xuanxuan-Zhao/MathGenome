import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory

namespace FourVolumeAnalysis.AN02

/-- AN02-D02-07. We take any extension of the family outside U.
Since U is open at p₀, the derivatives depend only on values in U. -/
theorem dominatedFDerivAt_integral
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (U : Set P) (p₀ : P) (f : P → S → Y) (L : S → P →L[ℝ] Y) (M : S → ℝ) :
    IsOpen U → p₀ ∈ U →
    AEStronglyMeasurable L μ →
    (∀ p ∈ U, AEStronglyMeasurable (f p) μ) →
    Integrable (f p₀) μ → Integrable M μ →
    (∀ᵐ s ∂μ, 0 ≤ M s ∧ HasFDerivAt (fun p => f p s) (L s) p₀ ∧
      ∀ p ∈ U, ‖f p s - f p₀ s‖ ≤ M s * ‖p - p₀‖) →
    (∀ p ∈ U, Integrable (f p) μ) ∧ Integrable L μ ∧
      HasFDerivAt (fun p => ∫ s, f p s ∂μ) (∫ s, L s ∂μ) p₀ := by
  intro hU hp₀ hL hf hf₀ hM h
  have hbound := h.mono fun _ hs => hs.2.2
  refine ⟨?_, hasFDerivAt_integral_of_dominated_loc_of_lip' (𝕜 := ℝ)
    (hU.mem_nhds hp₀) hf hf₀ hL hbound hM (h.mono fun _ hs => hs.2.1)⟩
  intro p hp
  apply (hf₀.norm.add (hM.mul_const ‖p - p₀‖)).mono' (hf p hp)
  filter_upwards [hbound] with s hs
  calc
    ‖f p s‖ = ‖f p₀ s + (f p s - f p₀ s)‖ := by rw [add_sub_cancel]
    _ ≤ ‖f p₀ s‖ + ‖f p s - f p₀ s‖ := norm_add_le _ _
    _ ≤ ‖f p₀ s‖ + M s * ‖p - p₀‖ := add_le_add_right (hs p hp) _

end FourVolumeAnalysis.AN02
