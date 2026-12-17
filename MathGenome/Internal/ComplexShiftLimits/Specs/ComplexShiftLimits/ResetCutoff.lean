import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.DecidePowers

open Filter
open scoped Topology

namespace ComplexShiftLimits.ResetCutoffSpec

open ShiftSpec ResidueSpec ApproximationSpec DecisionDataSpec

/-- A positive cutoff equal to the integer part of the absolute frequency
as soon as that integer part is positive. -/
noncomputable def frequencyCutoff (s : ℝ) : Positive :=
  ⟨max 1 ⌊|s|⌋₊, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩

/-- Bounded prime distance persists at the frequency cutoffs, even when
those cutoffs grow subpolynomially in the original ones. -/
def persistenceStatement : Prop :=
  ∀ (v : Phase) (N : ℕ → Positive) (χ : ModelCharacter) (s : ℕ → ℝ),
    IsFixedCharacterApproximation v N χ s →
    Tendsto (fun j => |s j|) atTop atTop →
    IsFixedCharacterApproximation v (frequencyCutoff ∘ s) χ s

/-- Re-deciding the powers at the reset cutoffs gives one common sequence
carrying the generator, its linear frequency scale, and all its prime data. -/
def resetCutoffStatement : Prop :=
  ∀ (g : Phase) (r : Positive) (N : ℕ → Positive) (χ : ModelCharacter) (s : ℕ → ℝ),
    exactPowers g = {0} →
    IsFixedCharacterApproximation (g ^ (r : ℕ)) N χ s →
    Tendsto (fun j => |s j|) atTop atTop →
    ∃ (σ : ℕ → ℕ) (ξ : ℝ) (R : ℕ → Positive) (b : Positive)
      (ψ : ModelCharacter) (t : ℕ → ℝ) (w : Phase) (centre : Circle) (marks : ResidualMarkData),
      StrictMono σ ∧ (ξ = -1 ∨ ξ = 1) ∧
      (∀ j, s (σ j) = ξ * |s (σ j)|) ∧
      (∀ j, (R j : ℕ) = ⌊|s (σ j)|⌋₊) ∧
      IsFixedCharacterApproximation (g ^ (r : ℕ)) R χ (s ∘ σ) ∧
      IsSimultaneousPowerDecision g R ∧
      signedDecidedPowers g R = (AddSubgroup.zmultiples ((b : ℕ) : ℤ) : Set ℤ) ∧
      (b : ℕ) ∣ (r : ℕ) ∧
      Tendsto (fun j => t j / ((R j : ℕ) : ℝ)) atTop (𝓝 (ξ * (b : ℕ) / (r : ℕ))) ∧
      IsPoweredDecisionData (g ^ (b : ℕ)) R
        (.moving ψ t w 1 (ξ * (b : ℕ) / (r : ℕ)) centre marks)

end ComplexShiftLimits.ResetCutoffSpec
