import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_01

open P102.U4 TopologicalSpace Filter MeasureTheory
open scoped Topology ContDiff
namespace JointAnalysis.AN11.Expected

/-- Sequential weak density, testing against every compactly supported smooth test. -/
def smoothApprox : Prop :=
  ∀ {d : ℕ} (U : Opens (Space d)) (u : DistributionSpace ℂ U),
    ∃ f : ℕ → Space d → ℂ,
      (∀ n, ContDiffOn ℝ ∞ (f n) U) ∧
      ∀ φ : TestSpace ℂ U,
        Tendsto (fun n => regularDistribution U (f n) φ) atTop (𝓝 (u φ))

end JointAnalysis.AN11.Expected
