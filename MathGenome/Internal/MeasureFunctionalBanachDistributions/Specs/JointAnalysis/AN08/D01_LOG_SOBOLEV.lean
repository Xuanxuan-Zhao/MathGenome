import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.OUFlow

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)

def Specs.gaussianLogSobolev : Prop :=
  ∀ {n : ℕ} (h : E n → ℝ), ContDiff ℝ 2 h →
    ∀ l C : ℝ, 0 < l → (∀ x, l ≤ h x ∧ h x ≤ C) →
    (∀ x, ‖fderiv ℝ h x‖ ≤ C) →
    (∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C) →
    let m := ∫ x, h x ∂stdGaussian (E n)
    (∫ x, h x * Real.log (h x) ∂stdGaussian (E n)) - m * Real.log m ≤
      (1 / 2 : ℝ) * ∫ x, (∑ i, coordD i h x ^ 2) / h x ∂stdGaussian (E n)

end JointAnalysis.AN08
