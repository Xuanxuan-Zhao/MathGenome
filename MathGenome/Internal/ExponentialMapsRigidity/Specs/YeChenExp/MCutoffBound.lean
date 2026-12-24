import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRescale

open Filter
open scoped Topology

namespace Specs.YeChenExp.MCutoffBound

open CPuzzleDef Exp Limits MRegime MRescale Scales

/-- The bounds of (11.1), uniform in the positive cutoff and the base depth. -/
def cutoff_bound_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ), MRegime c μ → PuzzleBoundary c Γ →
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ (U : FreeUltrafilter) (r : ℕ → ℝ), IsScale U r →
        ∀ δ : ℝ, 0 < δ →
          ∀ᶠ n in freeFilter U,
            let N := cutoffTime c r δ n
            1 ≤ N ∧ (∀ m : ℕ, centralRadius c Γ (m + N) ≤ A * (b c N).toReal) ∧
              (b c N).toReal ≤ C * δ * r n

/-- Choose from any positive cutoff sequence tending to zero. At stage k,
P k j n is the j-th test at cutoff δ k and scale index n. The selection goes
to infinity and eventually retains all tests up through its selected stage. -/
def slow_cutoff_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ), MRegime c μ → PuzzleBoundary c Γ →
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ (U : FreeUltrafilter) (r : ℕ → ℝ), IsScale U r →
        ∀ (δ : ℕ → ℝ), (∀ k, 0 < δ k) → Tendsto δ atTop (𝓝 0) →
          ∀ (P : ℕ → ℕ → ℕ → Prop),
            (∀ k j, j ≤ k → ∀ᶠ n in freeFilter U, P k j n) →
            ∃ k : ℕ → ℕ, Tendsto k (freeFilter U) atTop ∧
              (∀ᶠ n in freeFilter U,
                let N := cutoffTime c r (δ (k n)) n
                1 ≤ N ∧ (∀ m : ℕ, centralRadius c Γ (m + N) ≤ A * (b c N).toReal) ∧
                  (b c N).toReal ≤ C * δ (k n) * r n ∧
                  ∀ j ≤ k n, P (k n) j n) ∧
              Tendsto (fun n => (b c (cutoffTime c r (δ (k n)) n)).toReal / r n)
                (freeFilter U) (𝓝 0)

end Specs.YeChenExp.MCutoffBound
