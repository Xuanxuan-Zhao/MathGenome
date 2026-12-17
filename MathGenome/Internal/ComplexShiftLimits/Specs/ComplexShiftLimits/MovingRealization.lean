import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel

namespace ComplexShiftLimits.MovingRealizationSpec

/-- Each admissible moving model is a joint limit of one fixed phase along
increasing cutoffs from any unbounded set, with arbitrary finite prime values. -/
def realizationStatement : Prop :=
  ∀ (r : ShiftSpec.Positive) (χ : ResidueSpec.ModelCharacter) (w : ShiftSpec.Phase)
    (d : ShiftSpec.Positive) (β : ℝ) (ρ : MeasureTheory.ProbabilityMeasure Circle),
    PhaseModelSpec.IsAdmissiblePhaseModel (.moving r χ w d β ρ) →
    ∀ (S : Set ShiftSpec.Positive), (∀ B : ShiftSpec.Positive, ∃ N ∈ S, B < N) →
      ∀ (P : Finset Nat.Primes) (v : P → Circle),
        ∃ (f : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive),
          (∀ p : P, f p.val.val = v p) ∧
          StrictMono N ∧ (∀ j, N j ∈ S) ∧
          ShiftSpec.IsMarkedShiftLimitAlong (fun _ => f.circleExtend) N
            (PhaseModelSpec.phaseModelMarkedLaw (.moving r χ w d β ρ))

end ComplexShiftLimits.MovingRealizationSpec
