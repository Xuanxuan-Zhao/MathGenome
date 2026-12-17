import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointNecessity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointRealization
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointInvariants
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointPredictionLaw

open Filter
open scoped Topology

namespace ComplexShiftLimits.JointPhaseSpec

open ShiftSpec (Phase Positive ProcessLaw IsOrdinaryShiftLimitAlong IsMarkedShiftLimitAlong jointRow)
open NoiseSpec (Torus)
open LatticeSpec (characterLattice)
open JointModelSpec (JointModelData IsAdmissibleJointModel jointModelLaw jointModelMarkedLaw
  jointFixedCentre)

/-- Theorem L. Ordinary limits of fixed phase tuples are exactly the admissible
joint models. Necessity retains the actual marks on a further subsequence of
the given cutoffs. Every model is realized by one fixed phase tuple with the
ordinary, marked and fixed-centre convergence along the same sequence. -/
def jointPhaseStatement : Prop :=
  (∀ {s : ℕ} (X : ProcessLaw (Torus s)),
    (∃ (f : Fin s → Phase) (N : ℕ → Positive),
      IsOrdinaryShiftLimitAlong (fun n i => f i (n : ℕ)) N X) ↔
    (∃ (b l : ℕ) (a : JointModelData s b l),
      IsAdmissibleJointModel a ∧ jointModelLaw a = X ∧ a.lattice = characterLattice X)) ∧
  JointNecessitySpec.jointNecessityStatement ∧
  (∀ {s b l : ℕ} (a : JointModelData s b l), IsAdmissibleJointModel a →
    ∃ (f : Fin s → Phase) (N : ℕ → Positive),
      IsOrdinaryShiftLimitAlong (fun n i => f i (n : ℕ)) N (jointModelLaw a) ∧
      IsMarkedShiftLimitAlong (fun _ => jointRow (fun i n => f i (n : ℕ))) N
        (jointModelMarkedLaw a) ∧
      Tendsto (fun j => jointFixedCentre a (N j)) atTop (𝓝 a.η)) ∧
  JointRealizationSpec.jointModelCharacterLatticeStatement ∧
  JointNecessitySpec.jointModelIndependentLiftStatement ∧
  JointInvariantsSpec.invariantDescriptionStatement ∧
  JointPredictionLawSpec.observedLawStatement ∧
  JointPredictionLawSpec.conditionalProductStatement ∧
  JointPredictionLawSpec.predictionStatement ∧
  JointPredictionLawSpec.processEntropyStatement

end ComplexShiftLimits.JointPhaseSpec
