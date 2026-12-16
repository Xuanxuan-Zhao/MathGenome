import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PowerData

namespace ShiftLimits.PowerSubgroupSpec

open PowerDataSpec

/-- A signed exponent with uniform conductor, distance and height bounds on these cutoffs. -/
def UniformPowerApproximation (f : Phase) (N : ℕ → ℕ+) (a : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j,
    ∃ (χ : LocalUniformity.ModelCharacter) (t : ℝ),
      (χ.character.conductor : ℝ) ≤ C ∧ TwistBounds (f ^ a) (N j) χ t C

abbrev uniformPowerApproximationType := type_of% @UniformPowerApproximation

def subgroupStatement : Prop :=
  ∀ (f : Phase) (N : ℕ → ℕ+),
    ∃ H : AddSubgroup ℤ, ∀ a : ℤ, a ∈ H ↔ UniformPowerApproximation f N a

/-- Finitely many initial cutoffs can be included by changing the uniform bound. -/
def eventualStatement : Prop :=
  ∀ (f : Phase) (N : ℕ → ℕ+) (a : ℤ),
    (∃ (C : ℝ) (J : ℕ), 0 < C ∧ ∀ j ≥ J,
      ∃ (χ : LocalUniformity.ModelCharacter) (t : ℝ),
        (χ.character.conductor : ℝ) ≤ C ∧ TwistBounds (f ^ a) (N j) χ t C) →
    UniformPowerApproximation f N a

/-- A bounded-conductor witness on a subsequence suffices in the fixed-character definition. -/
def admissibleStatement : Prop :=
  ∀ (f : Phase) (N : ℕ → ℕ+) (r : ℕ+),
    AdmissiblePower f N r ↔
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ UniformPowerApproximation f (N ∘ σ) (r : ℕ)

def leastPowerStatement : Prop :=
  ∀ {f : Phase} {N : ℕ → ℕ+} (data : PowerData f N) (a : ℤ) (σ : ℕ → ℕ),
    StrictMono σ → a ≠ 0 →
    UniformPowerApproximation f (selectedCutoffs data ∘ σ) a →
    0 < selectedPower data ∧ ((selectedPower data : ℕ) : ℤ) ∣ a

def multipleStatement : Prop :=
  ∀ {f : Phase} {N : ℕ → ℕ+} (data : PositivePowerData f N) (a : ℤ),
    ((data.power : ℕ) : ℤ) ∣ a →
    UniformPowerApproximation f (N ∘ data.approximation.subsequence) a

end ShiftLimits.PowerSubgroupSpec
