import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueErgodic
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass

open ShiftLimits.ProcessSpec

namespace ArithmeticShiftLaws.ResidueConverseSpec

/-- The observed law of independent sampling over the translated Haar residues is
ergodic and is an ordinary shift limit of deterministic phase-class rows. -/
def deterministicResidueRealizationStatement : Prop :=
  ∀ (r : ℕ) (law : ProcessLaw (Fin r → ℂ)) (d : Fin r → ℂ),
    ModelSpec.isResidueModelLaw law →
    ConditionalLawSpec.isErgodicValue law ∧
      ∃ (N : ℕ → ℕ+) (X : ℕ → ℕ → (Fin r → ℂ))
        (hN : CoreSpec.IsCutoffSequence (fun j => (N j : ℕ))),
        PhaseClassSpec.InPhaseApproximationClass (fun j => (N j : ℕ)) hN X ∧
        ShiftLawSpec.IsOrdinaryShiftLimitAlong d X N law

end ArithmeticShiftLaws.ResidueConverseSpec
