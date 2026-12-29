import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_TANGENT_CONE

open MeasureTheory
open scoped ENNReal
namespace A056.Varifold.NearMaximumTubeSpec

def statement : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m), 1 ≤ m → V.IsIntegral →
  ∀ H : U → E N, V.HasGeneralizedMeanCurvature H →
  ∀ p : ℝ≥0∞, (m : ℝ≥0∞) < p →
  (∀ K : Set U, IsCompact K → MemLp H p (V.weight.restrict K)) →
  ∀ k : ℕ, k ≤ m → ∀ a ∈ V.stratum k, ∀ δ : ℝ, 0 < δ →
  ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
    ∃ P : Submodule ℝ (E N), Module.finrank ℝ P = k ∧
      ∀ x ∈ Metric.ball a r, V.theta a - ENNReal.ofReal ε ≤ V.theta x →
        ∃ z ∈ P, dist (η a r x) z < δ

end A056.Varifold.NearMaximumTubeSpec
