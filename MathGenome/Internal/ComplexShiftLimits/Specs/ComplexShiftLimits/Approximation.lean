import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues

open Filter
open scoped Topology

namespace ComplexShiftLimits.ApproximationSpec

noncomputable section

/-- Equation (approx) with a single primitive character and specified frequencies.
A common constant bounds the distance and determines the polynomial height on
a tail of the cutoffs. -/
def IsFixedCharacterApproximation (v : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive)
    (χ : ResidueSpec.ModelCharacter) (t : ℕ → ℝ) : Prop :=
  Tendsto (fun j => (N j : ℕ)) atTop atTop ∧
    ∃ C : ℝ, ∀ᶠ j in atTop,
      ShiftSpec.delta (N j : ℕ) v (ResidueSpec.characterStar χ * ShiftSpec.twist (t j)) ≤ C ∧
        |t j| ≤ ((N j : ℕ) : ℝ) ^ C

/-- Existence of a fixed-character approximation along the given cutoffs. -/
def HasFixedCharacterApproximation (v : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive) : Prop :=
  ∃ (χ : ResidueSpec.ModelCharacter) (t : ℕ → ℝ), IsFixedCharacterApproximation v N χ t

/-- Exact pretence with specified primitive character, admissible phase and frequency. -/
def IsExactPretence (v : ShiftSpec.Phase) (χ : ResidueSpec.ModelCharacter)
    (w : ShiftSpec.Phase) (t : ℝ) : Prop :=
  ResidueSpec.AdmissiblePhase w ∧ v = ResidueSpec.characterStar χ * w * ShiftSpec.twist t

/-- The signed powers in the paper's set `𝒜(f)`. -/
def exactPowers (f : ShiftSpec.Phase) : Set ℤ :=
  {a | ∃ (χ : ResidueSpec.ModelCharacter) (w : ShiftSpec.Phase) (t : ℝ),
    IsExactPretence (f ^ a) χ w t}

/-- The completely multiplicative residual after removing the background at cutoff index `j`. -/
def movingResidual (v : ShiftSpec.Phase) (χ : ResidueSpec.ModelCharacter)
    (w : ShiftSpec.Phase) (t : ℕ → ℝ) (j : ℕ) : ShiftSpec.Phase :=
  v / (ResidueSpec.characterStar χ * w * ShiftSpec.twist (t j))

abbrev IsFixedCharacterApproximationType := type_of% @IsFixedCharacterApproximation
abbrev HasFixedCharacterApproximationType := type_of% @HasFixedCharacterApproximation
abbrev IsExactPretenceType := type_of% @IsExactPretence
abbrev exactPowersType := type_of% @exactPowers
abbrev movingResidualType := type_of% @movingResidual

end
end ComplexShiftLimits.ApproximationSpec
