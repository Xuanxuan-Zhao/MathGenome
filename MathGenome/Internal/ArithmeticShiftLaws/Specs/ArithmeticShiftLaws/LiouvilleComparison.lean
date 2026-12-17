import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountRows
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACharacterLaws
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EData

open Filter

namespace ArithmeticShiftLaws.LiouvilleComparisonSpec

/-- The Liouville phase fails every fixed bounded-modulus, polynomial-height
comparison test, eventually uniformly over the characters and frequencies. -/
def noComparisonStatement : Prop :=
  EDataSpec.RoughSeparation →
    ∀ C : ℝ, 0 < C → ∀ᶠ N : ℕ in atTop,
      ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ C →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
          |t| ≤ C * (N : ℝ) ^ C →
          C < CharacterPhaseSpec.primeDistance N CountRowsSpec.liouvillePhase
            (fun n => (CharacterPhaseSpec.characterStar χ * CharacterPhaseSpec.twist t) n)

end ArithmeticShiftLaws.LiouvilleComparisonSpec
