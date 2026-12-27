import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section
open MeasureTheory Filter P102.U4
open scoped Topology ENNReal ContDiff

namespace JointAnalysis.AN11.Expected

/-- AN11-C02-02, regular case. The set integral is the bilinear pairing
on the translated test for all sufficiently small positive scales on K. -/
def localLpSmoothing : Prop :=
  ∀ {d : ℕ} {U : Set (Space d)}, IsOpen U →
  ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
  ∀ (f : Space d → ℂ),
    (∀ K : Set (Space d), IsCompact K → K ⊆ U → MemLp f p (volume.restrict K)) →
  ∀ (ρ : Space d → ℝ), ContDiff ℝ ∞ ρ → (∀ x, 0 ≤ ρ x) →
    (∫ x, ρ x) = 1 → tsupport ρ ⊆ Metric.closedBall 0 1 →
  ∀ K : Set (Space d), IsCompact K → K ⊆ U →
    Tendsto (fun ε : ℝ => eLpNorm (fun x =>
      (∫ y in U, f y * (((ε ^ d)⁻¹ * ρ (ε⁻¹ • (x - y)) : ℝ) : ℂ)) - f x)
      p (volume.restrict K)) (𝓝[>] 0) (𝓝 0)

end JointAnalysis.AN11.Expected
