import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs

open Filter
open scoped Topology

namespace ShiftLimits.DyadicTwistSpec

/-- Local cube bias on integer dyadic windows gives uniformly bounded
conductors and distances, and a twist at the window-dependent height. -/
def subsequence : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∀ (v : Phase) (X H : ℕ → ℕ) (δ : ℝ), 0 < δ →
    Tendsto X atTop atTop → Tendsto H atTop atTop →
    (∀ᶠ j in atTop, H j ≤ X j) →
    (∀ᶠ j in atTop, δ ≤ OrdinaryV89.dyadicCubeAverage s (H j) v.toArithmeticSequence (X j)) →
    ∃ (ι : ℕ → ℕ), StrictMono ι ∧
      ∃ (Q : ℕ) (D C : ℝ), 0 < Q ∧ 0 < D ∧ 0 < C ∧
        ∀ j, ∃ (χ : LocalUniformity.ModelCharacter) (τ : ℝ),
          χ.character.conductor ≤ Q ∧
          OrdinaryV89.pretentiousDistanceSq v.toArithmeticSequence
            (OrdinaryV89.characterTwist χ.character τ) (X (ι j)) ≤ D ∧
          |τ| ≤ C * ((X (ι j) : ℝ) / (H (ι j) : ℝ)) ^ s

/-- At cutoffs comparable to the quotient of the window scales in the
source application, the same twists control the circle distance. -/
def atCutoffs : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∀ (v : Phase) (X H N : ℕ → ℕ) (δ K : ℝ), 0 < δ → 0 < K →
    Tendsto X atTop atTop → Tendsto H atTop atTop →
    (∀ᶠ j in atTop, H j ≤ X j) →
    (∀ᶠ j in atTop, δ ≤ OrdinaryV89.dyadicCubeAverage s (H j) v.toArithmeticSequence (X j)) →
    (∀ᶠ j in atTop, N j ≤ X j ∧ (X j : ℝ) ≤ K * (H j : ℝ) * (N j : ℝ)) →
    ∃ (ι : ℕ → ℕ), StrictMono ι ∧
      ∃ (Q : ℕ) (D C E T : ℝ), 0 < Q ∧ 0 < D ∧ 0 < C ∧ 0 < E ∧ 0 < T ∧
        ∀ j, ∃ (χ : LocalUniformity.ModelCharacter) (τ : ℝ),
          χ.character.conductor ≤ Q ∧
          OrdinaryV89.pretentiousDistanceSq v.toArithmeticSequence
            (OrdinaryV89.characterTwist χ.character τ) (X (ι j)) ≤ D ∧
          |τ| ≤ C * ((X (ι j) : ℝ) / (H (ι j) : ℝ)) ^ s ∧
          Phase.delta (N (ι j)) v (Phase.characterStar χ * Phase.twist τ) ≤ E ∧
          |τ| ≤ T * (N (ι j) : ℝ) ^ s

end ShiftLimits.DyadicTwistSpec
