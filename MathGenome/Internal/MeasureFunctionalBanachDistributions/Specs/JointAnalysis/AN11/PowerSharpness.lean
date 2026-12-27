import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_01

open MeasureTheory TopologicalSpace Filter Metric P102.U4
open scoped ENNReal Topology
namespace JointAnalysis.AN11.Expected

/-- The same sequence works for all supercritical powers and coefficients.
Integration on the interior ball suffices even for unbounded ambient domains. -/
def PowerSharpness : Prop :=
  ∀ {d m : ℕ} (_ : 1 ≤ m) (_ : m < d) (𝕜 : Type) [RCLike 𝕜]
    (Ω : Opens (Space d)) (z : Space d) (R : ℝ), 0 < R → ball z R ⊆ Ω →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p = ENNReal.ofReal ((d : ℝ) / m) →
    ∃ φ : ℕ → TestSpace 𝕜 Ω,
      (∀ n, tsupport (φ n) ⊆ ball z R ∧
        ∃ u : Sobolev 𝕜 Ω m p, sobolevUnderlying u = testToDomainLp Ω p (φ n) ∧ ‖u‖ ≤ 1) ∧
      ∀ a c : ℝ, p.toReal / (p.toReal - 1) < a → 0 < c →
        Tendsto (fun n => ∫ x in ball z R, Real.exp (c * ‖φ n x‖ ^ a)) atTop atTop

end JointAnalysis.AN11.Expected
