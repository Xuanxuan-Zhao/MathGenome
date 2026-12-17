import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.AnalyticData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms

open Filter LocalUniformity
open scoped Topology

namespace ComplexShiftLimits.Companion.NilsequenceBiasSpec

/-- Failure of dyadic local Gowers vanishing for varying phases gives a single
fixed nilsequence test with positive normalized bias on a subsequence. -/
def subsequenceStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s →
    ∀ (f : ℕ → ShiftSpec.Phase) (X H : ℕ → ℝ),
      Tendsto X atTop atTop → Tendsto H atTop atTop →
      (∀ᶠ j in atTop, H j ≤ X j) →
      ¬ Tendsto (fun j => AnalyticDataSpec.meanLocalGowers s
        (f j).toArithmeticSequence (X j) (H j)) atTop (𝓝 0) →
      ∃ (k : ℕ) (_ : k ≤ s - 1) (N : NilpotentLieGroup.{0,0})
        (M : FilteredNilmanifold N k) (d : ℕ) (B : AdaptedIntegralBasis M d)
        (F : M.Quotient → ℂ),
        AtomSpec.IsFixedObservable B F ∧
        ∃ (η : ℝ), 0 < η ∧ ∃ (ι : ℕ → ℕ), StrictMono ι ∧
          ∀ j, ShortAdmissible (X (ι j)) (H (ι j)) ∧
            η * (X (ι j) * H (ι j)) ≤
              AtomSpec.localUniformity F (f (ι j)).toArithmeticSequence (X (ι j)) (H (ι j))

end ComplexShiftLimits.Companion.NilsequenceBiasSpec
