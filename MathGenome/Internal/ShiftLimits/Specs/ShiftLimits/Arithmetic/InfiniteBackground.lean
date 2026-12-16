import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.ResidueBackground
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.RotationTail

open Filter MeasureTheory
open scoped Topology ShiftLimits.ResidueBackgroundSpec

namespace ShiftLimits.InfiniteBackgroundSpec
noncomputable section
set_option synthInstance.maxSize 300

open ProcessSpec ResidueBackgroundSpec EntropySpec

/-- The fixed pair of phases sampled around the same uniform prefix point. -/
def phasePairRow (χ : LocalUniformity.ModelCharacter) (w : Phase) :
    Path (Circle × Circle) :=
  pairPaths (Phase.characterStar χ).circleExtend w.circleExtend

/-- A prescribed joint limit is the image of the residue process in an
enlargement. The two decoding functions work at every site on one conull set. -/
def factorStatement : Prop :=
  ∀ (χ : LocalUniformity.ModelCharacter) (w : Phase), Summable (RotationTailData.chordWeight w) →
    ∀ (N : ℕ → ℕ+) (ν : ProcessLaw (Circle × Circle)),
      IsShiftLimitAlong (fun _ => phasePairRow χ w) N ν →
      ∃ (φ : ℕ → ℕ) (μ : ProcessLaw ((Circle × Circle) × Background))
        (c d : Residues → Circle),
        StrictMono φ ∧
        IsShiftLimitAlong (fun _ => adjoinRow χ w (phasePairRow χ w)) (N ∘ φ) μ ∧
        Stationary μ ∧ firstProcessMarginal μ = ν ∧ Measurable c ∧ Measurable d ∧
        (∀ᵐ x ∂(μ : Measure (Path ((Circle × Circle) × Background))), ∀ i,
          (x i).1 = (c (x i).2.1, d (x i).2.1))

/-- Every prescribed ordinary joint shift limit of the completed primitive
character and the fixed square-summable prime perturbation has zero entropy. -/
def entropyStatement : Prop :=
  ∀ (χ : LocalUniformity.ModelCharacter) (w : Phase), Summable (RotationTailData.chordWeight w) →
    ∀ (N : ℕ → ℕ+) (ν : ProcessLaw (Circle × Circle)),
      IsShiftLimitAlong (fun _ => phasePairRow χ w) N ν → processEntropy ν = 0

end
end ShiftLimits.InfiniteBackgroundSpec
