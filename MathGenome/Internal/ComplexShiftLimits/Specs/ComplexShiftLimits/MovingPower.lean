import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MovingStage
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.MovingPowerSpec

open ShiftSpec ResidueSpec PolynomialSpec NoiseSpec

noncomputable section

/-- The powered moving model, with its actual joint sampling marks. -/
abbrev movingLaw (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (ρ : ProbabilityMeasure Circle) : MarkedLaw Circle :=
  PhaseModelSpec.poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw d β) ρ

/-- The logarithmic energy of the prime mark on the part-size interval. -/
def stepEnergy (K : PartSize → Circle) : ℝ :=
  ∫ x in Set.Ioc (0 : ℝ) 1, ‖(1 : ℂ) - (extendMark (E := Circle) K x : ℂ)‖ ^ 2 / x

abbrev stepEnergyType := type_of% @stepEnergy

def realizationStatement : Prop :=
  ∀ (χ : ModelCharacter) (w : Phase), AdmissiblePhase w →
    ∀ (d : Positive) (β : ℝ) (ρ : ProbabilityMeasure Circle), ρ ∈ circleNoise →
      ∀ (S : Set Positive), (∀ B : Positive, ∃ N ∈ S, B < N) →
        ∀ (B : ℕ) (old : ℕ → Circle),
          ∃ (F : Phase) (N : ℕ → Positive),
            (∀ p : ℕ, p.Prime → p ≤ B → F p = old p) ∧
            StrictMono N ∧ (∀ j, N j ∈ S) ∧
            IsMarkedShiftLimitAlong (fun _ => F.circleExtend) N (movingLaw χ w d β ρ)

def boundedEnergyRealizationStatement : Prop :=
  ∀ (χ : ModelCharacter) (w : Phase), AdmissiblePhase w →
    ∀ (d : Positive) (β : ℝ) (ρ : ProbabilityMeasure Circle)
      (K : ℕ → PartSize → Circle) (c : ℕ → Circle),
      (∀ j, IsIntervalStepMark (K j)) →
      Tendsto (fun j => rotateLaw (c j) (stepNoiseLaw (K j))) atTop (𝓝 ρ) →
      (∃ C : ℝ, ∀ j, stepEnergy (K j) ≤ C) →
      ∀ (S : Set Positive), (∀ B : Positive, ∃ N ∈ S, B < N) →
        ∀ (B : ℕ) (old : ℕ → Circle),
          ∃ (F : Phase) (N : ℕ → Positive) (t : ℕ → ℝ),
            (∀ p : ℕ, p.Prime → p ≤ B → F p = old p) ∧
            StrictMono N ∧ (∀ j, N j ∈ S) ∧
            IsMarkedShiftLimitAlong (fun _ => F.circleExtend) N (movingLaw χ w d β ρ) ∧
            HasPolynomialScale d β N t ∧
            (∀ j, t j ≤ OldPrimesSpec.targetTime d β (1 / 2) (N j)) ∧
            (∃ C : ℝ, ∀ j,
              delta (N j : ℕ) F (characterStar χ * w * twist (t j)) ≤ C)

end

end ComplexShiftLimits.MovingPowerSpec
