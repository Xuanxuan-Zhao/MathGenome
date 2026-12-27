import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.OUFlow

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)

def Specs.entropyDissipation : Prop :=
  ∀ {n : ℕ} (h : E n → ℝ), ContDiff ℝ 2 h →
    ∀ l C : ℝ, 0 < l → (∀ x, l ≤ h x ∧ h x ≤ C) →
    (∀ x, ‖fderiv ℝ h x‖ ≤ C) →
    (∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C) →
    let m := ∫ x, h x ∂stdGaussian (E n)
    let S := fun t : ℝ => ∫ x, ouFlow t h x * Real.log (ouFlow t h x) ∂stdGaussian (E n)
    Tendsto S (𝓝[>] 0) (𝓝 (∫ x, h x * Real.log (h x) ∂stdGaussian (E n))) ∧
    Tendsto S atTop (𝓝 (m * Real.log m)) ∧
    ∀ t : ℝ, 0 < t → HasDerivAt S
      (-(∫ x, (∑ i, coordD i (ouFlow t h) x ^ 2) / ouFlow t h x ∂stdGaussian (E n))) t

end JointAnalysis.AN08
