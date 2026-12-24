import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHistoryDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits
import Mathlib.Analysis.Calculus.Deriv.Basic

open Filter
open scoped Topology

namespace Specs.YeChenExp.CCluster

/-- Two counted lags have a negligible relative gap and a well-defined rescaled
inverse composition on the closed half disk. The conclusion describes that
composition by its domain and inverse equation. -/
def closeHistoryBranches_type : Prop :=
  ∀ (l : Filter ℕ), l ≤ atTop →
    ∀ (F : ℂ → ℂ) (τ : ℕ → ℂ ≃ᵃ[ℂ] ℂ) (r : ℕ → ℝ)
      (A L : ℕ → ℕ) (h : ℕ → ℕ → ℂ → ℂ) (S : ℕ → Finset ℕ) (ρ : ℕ → ℕ → ℝ),
    (∀ᶠ n in l, CHistoryDef.IsAffineInverseHistory F (τ n) (r n) (L n) (h n)) →
    (∀ᶠ n in l, ∀ j ∈ S n, A n < j ∧ j ≤ L n ∧ 0 < ρ n j) →
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in l, ∀ j ∈ S n,
      c * ρ n j ≤ r n * ‖deriv (h n j) 0‖ ∧ r n * ‖deriv (h n j) 0‖ ≤ C * ρ n j) →
    (∀ η : ℝ, 0 < η → Tendsto (fun n =>
      CHistoryDef.shortIntervalMultiplicity η (A n) (S n) (CHistoryDef.historyMark (h n)) (ρ n))
      l atTop) →
    ∃ (I D : ℕ → ℕ) (J : ℕ → ℂ → ℂ),
      (∀ᶠ n in l, I n ∈ S n ∧ I n + D n ∈ S n ∧ 0 < D n ∧
        ∀ Z ∈ Metric.closedBall (0 : ℂ) (1 / 2),
          J n Z ∈ Base.unitDisk ∧
            h n (I n) ((r n : ℂ) * J n Z) = h n (I n + D n) ((r n : ℂ) * Z)) ∧
      Tendsto (fun n => (D n : ℝ) / ((I n : ℝ) - A n)) l (𝓝 0) ∧
      TendstoUniformlyOn J id l (Metric.closedBall (0 : ℂ) (1 / 2))

end Specs.YeChenExp.CCluster
