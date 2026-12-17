import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel
import Mathlib.Topology.Baire.Lemmas

open Filter
open scoped Topology

namespace ComplexShiftLimits.GenericPhasesSpec

open ShiftSpec PhaseModelSpec

abbrev PrimeAssignment := Nat.Primes → Circle

/-- Extend prime assignments to completely multiplicative circle phases. -/
noncomputable def assignedPhase (v : PrimeAssignment) : Phase :=
  ofPrimeValues fun p => if hp : p.Prime then v ⟨p, hp⟩ else 1

/-- The Haar and admissible moving models. -/
def IsMovingOrHaar (a : PhaseModelData) : Prop :=
  match a with
  | .haar => True
  | .fixed .. => False
  | .moving .. => IsAdmissiblePhaseModel a

def empiricalContinuityStatement : Prop :=
  ∀ N : Positive, Continuous fun v : PrimeAssignment =>
    markedEmpiricalLaw (assignedPhase v).circleExtend N

/-- Every listed law occurs with actual marks along increasing cutoffs in
the prescribed set. All observed limits, even through arbitrary divergent
cutoffs, belong to the same list. -/
def universalAssignments (S : Set Positive) : Set PrimeAssignment :=
  {v |
    (∀ a : PhaseModelData, IsMovingOrHaar a →
      ∃ N : ℕ → Positive, StrictMono N ∧ (∀ j, N j ∈ S) ∧
        IsMarkedShiftLimitAlong (fun _ => (assignedPhase v).circleExtend) N
          (phaseModelMarkedLaw a)) ∧
    shiftLimitSet (assignedPhase v).circleExtend =
      phaseModelLaw '' {a | IsMovingOrHaar a}}

def genericRealizationStatement : Prop :=
  ∀ S : Set Positive, (∀ B : Positive, ∃ N ∈ S, B < N) →
    Dense (universalAssignments S) ∧ universalAssignments S ∈ residual PrimeAssignment

end ComplexShiftLimits.GenericPhasesSpec
