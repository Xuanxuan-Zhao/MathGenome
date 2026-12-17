import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.AnalyticData

open Filter
open scoped Topology

namespace ComplexShiftLimits.Companion.DyadicInverseSpec

/-- Companion §22(i): nonvanishing dyadic local Gowers means for varying phases
give bounded-conductor twist approximations on a further subsequence. -/
def subsequenceStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s →
    ∀ (f : ℕ → ShiftSpec.Phase) (X H : ℕ → ℝ),
      Tendsto X atTop atTop → Tendsto H atTop atTop →
      (∀ᶠ j in atTop, H j ≤ X j) →
      ¬ Tendsto (fun j => AnalyticDataSpec.meanLocalGowers s
        (f j).toArithmeticSequence (X j) (H j)) atTop (𝓝 0) →
      ∃ (ι : ℕ → ℕ), StrictMono ι ∧
        ∃ (Q : ℕ) (C D : ℝ), 0 < Q ∧ 0 < C ∧ 0 < D ∧
          ∃ (χ : ℕ → ResidueSpec.ModelCharacter) (τ : ℕ → ℝ),
            ∀ j, (χ j).character.conductor ≤ Q ∧
              |τ j| ≤ C * (X (ι j) / H (ι j)) ^ s ∧
              AnalyticDataSpec.primeDistance (X (ι j)) (f (ι j))
                (AnalyticDataSpec.twistPhase (χ j) (τ j)) ≤ D

end ComplexShiftLimits.Companion.DyadicInverseSpec
