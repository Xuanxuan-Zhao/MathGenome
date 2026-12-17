import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Residues
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass

namespace ArithmeticShiftLaws.LocalPASpec

open CoreSpec PhaseClassSpec ResidueSpecs

/-- Joint tests of the compatible residue system and the clipped macroscopic position
admit phase approximation in ordinary prefix mean. -/
def residuePositionPhaseApproximationStatement : Prop :=
  ∀ (N : ℕ → ℕ) (_ : IsCutoffSequence N),
    ∀ f : C(profiniteIntValue × Set.Icc (0 : ℝ) 1, ℂ),
      IsPhaseApproximable N (fun j n => f ((n : profiniteIntValue),
        ⟨min 1 ((n : ℝ) / (N j : ℝ)),
          le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
          min_le_left _ _⟩))

end ArithmeticShiftLaws.LocalPASpec
