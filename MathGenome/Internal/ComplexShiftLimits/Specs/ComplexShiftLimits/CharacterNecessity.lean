import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SupportCharacters

namespace ComplexShiftLimits.CharacterNecessitySpec

open ShiftSpec JointTestSpec

/-- Full joint convergence gives full convergence of every common-support
character word on the retained tuple. -/
def fullCharactersStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Positive → ℂ),
    (∀ i, IsMultiplicative (f i)) → FullModulusWords f →
    FullJointWords f → FullMaskedCharacterWords f

/-- Full convergence of the scalar tests forces the prime character
alternatives, under the individual full modulus word hypothesis. -/
def primeTestsStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Positive → ℂ),
    (∀ i, IsMultiplicative (f i)) → FullModulusWords f →
    FullMaskedCharacterWords f → JointPrimeCharacterTests f

end ComplexShiftLimits.CharacterNecessitySpec
