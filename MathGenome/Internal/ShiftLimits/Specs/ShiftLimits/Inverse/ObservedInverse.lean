import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase

namespace ShiftLimits.ObservedInverseSpec

/-- Theorem 6.1: each site of a large mixed correlation has a bounded-conductor
twist at the cutoff of that correlation. -/
def twistAtContributingSites : Prop :=
  ∀ (k : ℕ) (v : Fin k → Phase) (h : Fin k → ℤ),
    Function.Injective h → ∀ δ : ℝ, 0 < δ →
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ N : ℕ, N₀ ≤ N → δ ≤ ‖Phase.mixedShiftAverage N v h‖ →
        ∀ j : Fin k, ∃ (χ : LocalUniformity.ModelCharacter) (t : ℝ),
          (χ.character.conductor : ℝ) ≤ C ∧
          |t| ≤ C * (N : ℝ) ^ (max k 2) ∧
          Phase.delta N (v j) (Phase.characterStar χ * Phase.twist t) ≤ C

end ShiftLimits.ObservedInverseSpec
