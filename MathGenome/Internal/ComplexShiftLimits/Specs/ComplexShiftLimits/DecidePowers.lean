import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.DecisionData

open Filter

namespace ComplexShiftLimits.DecidePowersSpec

open ShiftSpec DecisionDataSpec

/-- All positive powers can be decided along one subsequence of the prescribed cutoffs. -/
def extractionStatement : Prop :=
  ∀ (f : Phase) (N : ℕ → Positive),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∃ s : ℕ → ℕ, StrictMono s ∧ IsSimultaneousPowerDecision f (N ∘ s)

/-- The positive and negative decisions each persist along further subsequences. -/
def subsequenceStatement : Prop :=
  ∀ (f : Phase) (N : ℕ → Positive) (s : ℕ → ℕ), StrictMono s →
    ∀ b : Positive,
      (b ∈ decidedPowers f N → b ∈ decidedPowers f (N ∘ s)) ∧
      (IsNegativePowerDecision f N b → IsNegativePowerDecision f (N ∘ s) b)

/-- Changing finitely many initial cutoffs does not change either decision. -/
def eventualEqStatement : Prop :=
  ∀ (f : Phase) (N M : ℕ → Positive), N =ᶠ[atTop] M →
    ∀ b : Positive,
      (b ∈ decidedPowers f N ↔ b ∈ decidedPowers f M) ∧
      (IsNegativePowerDecision f N b ↔ IsNegativePowerDecision f M b)

/-- The successful indices, both signs and zero, form an additive subgroup. -/
def subgroupStatement : Prop :=
  ∀ (f : Phase) (N : ℕ → Positive), IsSimultaneousPowerDecision f N →
    ∃ H : AddSubgroup ℤ, (H : Set ℤ) = signedDecidedPowers f N

end ComplexShiftLimits.DecidePowersSpec
