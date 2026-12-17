import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.SignHarmonics

namespace ComplexShiftLimits.LiouvilleIndexSpec

/-- The exceptional primes for agreement with the completed character have a
finite sum of reciprocals. -/
def HasSummablePrimeExceptions (f : ShiftSpec.Phase) (χ : ResidueSpec.ModelCharacter) :
    Prop := by
  classical
  exact Summable (fun p : ℕ =>
    (if p.Prime ∧ f p ≠ ResidueSpec.characterStar χ p then (1 : ℝ) else 0) / (p : ℝ))

abbrev HasSummablePrimeExceptionsType := type_of% HasSummablePrimeExceptions

/-- The first power of Liouville cannot agree with any completed primitive
character outside a set of primes with summable reciprocals. -/
def noFirstPowerStatement : Prop :=
  ∀ χ : ResidueSpec.ModelCharacter,
    ¬ HasSummablePrimeExceptions ShiftLimits.SignHarmonicsSpec.liouvillePhase χ

/-- The least positive exponent in the finite-alphabet prime criterion is two,
and the trivial primitive character gives exact agreement with the square. -/
def leastPowerStatement : Prop :=
  IsLeast {e : ℕ | 0 < e ∧ ∃ χ : ResidueSpec.ModelCharacter,
    HasSummablePrimeExceptions (ShiftLimits.SignHarmonicsSpec.liouvillePhase ^ e) χ} 2 ∧
  ∃ χ : ResidueSpec.ModelCharacter, χ.character.conductor = 1 ∧
    ShiftLimits.SignHarmonicsSpec.liouvillePhase ^ (2 : ℕ) = ResidueSpec.characterStar χ ∧
    ShiftLimits.SignHarmonicsSpec.liouvillePhase ^ (2 : ℕ) =
      ResidueSpec.characterStar χ * (1 : ShiftSpec.Phase) * ShiftSpec.twist 0

end ComplexShiftLimits.LiouvilleIndexSpec
