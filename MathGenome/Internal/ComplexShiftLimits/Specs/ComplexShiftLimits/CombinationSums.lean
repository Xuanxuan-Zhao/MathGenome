import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CombinationPhase
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Oscillation
import Mathlib.Analysis.Normed.Group.Constructions

namespace ComplexShiftLimits.Specs

open Filter OscillationSpec

/-- Cancellation for the common phase when its maximum absolute coefficient
diverges at most polynomially. The cutoff can tend to infinity along an
arbitrary sequence, and the subinterval may depend on the cutoff. -/
def combinationSumCancellationProp : Prop :=
  ∀ (K q : ℕ) (r : ℤ) (ε B P : ℝ) (N : ℕ → ℝ) (Λ : ℕ → Fin (K + 1) → ℝ),
    0 < q → 0 < ε → 0 < B →
    Tendsto N atTop atTop →
    Tendsto (fun i => ‖Λ i‖) atTop atTop →
    (∀ᶠ i in atTop, ‖Λ i‖ ≤ B * (N i) ^ P) →
    UniformCancellation q r N (fun i x => combinationPhaseValue K (Λ i) (x / N i))
      (fun i => Set.Icc (ε * N i) (N i))

end ComplexShiftLimits.Specs
