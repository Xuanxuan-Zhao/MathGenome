import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel

namespace ComplexShiftLimits.PhaseClassificationSpec

open ShiftSpec ResidueSpec PhaseModelSpec

/-- The circle-valued ordinary limits of fixed completely multiplicative functions
are exactly the admissible Haar, fixed-frequency and moving-frequency laws. -/
def phaseClassificationStatement : Prop :=
  {X : ProcessLaw Circle | ∃ (f : Phase) (N : ℕ → Positive),
      IsOrdinaryShiftLimitAlong (fun n => f (n : ℕ)) N X} =
  {X : ProcessLaw Circle | ∃ a : PhaseModelData,
      IsAdmissiblePhaseModel a ∧ X = phaseModelLaw a}

/-- Along a further subsequence, the actual sampling residue and position converge
jointly with the path to the marks of the same model. -/
def phaseClassificationMarkedNecessityStatement : Prop :=
  ∀ (f : Phase) (N : ℕ → Positive) (X : ProcessLaw Circle),
    IsOrdinaryShiftLimitAlong (fun n => f (n : ℕ)) N X →
    ∃ (σ : ℕ → ℕ) (a : PhaseModelData),
      StrictMono σ ∧ IsAdmissiblePhaseModel a ∧ X = phaseModelLaw a ∧
      IsMarkedShiftLimitAlong (fun _ => f.circleExtend) (N ∘ σ) (phaseModelMarkedLaw a)

/-- Each admissible model, with its marks, is realized by a single fixed
completely multiplicative circle function. -/
def phaseClassificationMarkedRealizationStatement : Prop :=
  ∀ a : PhaseModelData, IsAdmissiblePhaseModel a →
    ∃ (f : Phase) (N : ℕ → Positive),
      IsMarkedShiftLimitAlong (fun _ => f.circleExtend) N (phaseModelMarkedLaw a)

/-- At nonzero fixed frequency the rotation in the model can be arbitrary. -/
def phaseClassificationAllFixedCentresStatement : Prop :=
  ∀ (r : Positive) (χ : ModelCharacter) (w : Phase) (t : ℝ),
    AdmissiblePhase w → t ≠ 0 → ∀ η : Circle,
      IsAdmissiblePhaseModel (.fixed r χ w t η)

end ComplexShiftLimits.PhaseClassificationSpec
