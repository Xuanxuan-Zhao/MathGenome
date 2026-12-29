import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

namespace FourVolumes.EQ01.C02_05.Spec
open FourVolumes.EQ01.Spatial.Spec

/-- EQ01-C02-05. The ambient extensions are compared only on the open set.
Uniqueness holds even among continuous representatives. -/
def WeylStatement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (T : Distribution ℝ Ω),
    P201.distributionLaplacian T = 0 →
    ∃ u : Space n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) u Ω ∧
      (∀ x ∈ Ω, laplacian u x = 0) ∧
      P201.regularDistribution Ω u = T ∧
      ∀ v : Space n → ℝ, ContinuousOn v Ω → P201.regularDistribution Ω v = T →
        Set.EqOn v u Ω

end FourVolumes.EQ01.C02_05.Spec
