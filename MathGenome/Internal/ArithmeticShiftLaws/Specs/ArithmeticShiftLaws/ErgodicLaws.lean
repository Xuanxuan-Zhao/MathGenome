import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueRepresentation
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueConverse
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.NecessityD

open MeasureTheory

namespace ArithmeticShiftLaws.ErgodicLawsSpec

universe u v

/-- Among the full model laws, the ergodic observed laws are exactly the laws
sampled independently over Haar residues with a single translated kernel. -/
def ergodicModelLawsStatement : Prop :=
  ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E]
    (law : ShiftLawSpec.ProcessLaw E),
    (ModelSpec.isModelLaw.{u, v} law ∧ ConditionalLawSpec.isErgodicValue law) ↔
      ModelSpec.isResidueModelLaw law

/-- Residue sampling admits deterministic realization in the phase approximation class,
along a diverging sequence of positive cutoffs. -/
def ergodicResidueRealizationStatement : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℂ) (law : ShiftLawSpec.ProcessLaw (Fin r → ℂ)),
    ModelSpec.isResidueModelLaw law →
    ConditionalLawSpec.isErgodicValue law ∧
      ∃ (N : ℕ → ℕ+) (X : ℕ → ℕ → Fin r → ℂ)
        (hN : CoreSpec.IsCutoffSequence (fun j => (N j : ℕ))),
        PhaseClassSpec.InPhaseApproximationClass (fun j => (N j : ℕ)) hN X ∧
        ShiftLawSpec.IsOrdinaryShiftLimitAlong d X N law

/-- Under (I) and (L), residue sampling characterizes the ergodic ordinary
subsequential shift limits of tight rows in the phase approximation class. -/
def ergodicOrdinaryShiftLawsStatement : Prop :=
  APhaseEstimatesSpec.PhaseInverseEstimate →
  APhaseEstimatesSpec.PhaseResidualFactorization →
  ∀ (r : ℕ) (d : Fin r → ℂ) (law : ShiftLawSpec.ProcessLaw (Fin r → ℂ)),
    (ConditionalLawSpec.isErgodicValue law ∧
      ∃ (N : ℕ → ℕ+) (X : ℕ → ℕ → Fin r → ℂ)
        (hN : CoreSpec.IsCutoffSequence (fun j => (N j : ℕ))),
        PhaseClassSpec.InPhaseApproximationClass (fun j => (N j : ℕ)) hN X ∧
        ShiftLawSpec.IsOrdinaryShiftLimit d X N law) ↔
    ModelSpec.isResidueModelLaw law

end ArithmeticShiftLaws.ErgodicLawsSpec
