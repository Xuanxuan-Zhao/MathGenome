import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MixingCriterion
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Prediction

open Function MeasureTheory
open scoped ENNReal
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.SpectrumPredictionSpec

open QuotientRotationSpec

local notation "R" => ResidueSpecs.profiniteIntValue
local notation "mR" => ResidueSpecs.haarValue

/-- Corollary 14.5. The quotient is represented by its retained character
coordinates, with the pushforward of residue Haar measure. The two formulas
hold for every residue representation of the law. -/
def spectrumPredictionStatement.{u,v} : Prop :=
  ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] (law : ProcessLaw E),
    ModelSpec.isModelLaw.{u,v} law → ConditionalLawSpec.isErgodicValue law →
    (∃ (H : Subgroup Character) (F : Path E → H → Circle),
      (∀ χ : H, Continuous χ.val) ∧
      (∀ z w : R, characterMap H z = characterMap H w ↔ z - w ∈ commonKernel H) ∧
      (∀ z : R, characterMap H (ResidueSpecs.translateValue 1 z) =
        rotation H (characterMap H z)) ∧
      MeasurePreserving F (law : Measure (Path E)) (Measure.map (characterMap H) mR) ∧
      (F ∘ shift =ᵐ[(law : Measure (Path E))] rotation H ∘ F) ∧
      IsPinskerField law inferInstance
        (completedField (law : Measure (Path E)) (MeasurableSpace.comap F inferInstance))) ∧
    (∀ lam : ℂ, InvariantDataSpec.isShiftEigenvalue law lam →
      ∃ n : ℕ, 0 < n ∧ lam ^ n = 1) ∧
    (ConditionalLawSpec.isTotallyErgodicValue law ↔ ConditionalLawSpec.isWeaklyMixingValue law) ∧
    (ConditionalLawSpec.isWeaklyMixingValue law ↔ InvariantDataSpec.isIID law) ∧
    ∀ (k : R → ProbabilityMeasure E) (joint : ProbabilityMeasure (R × Path E)),
      ModelSpec.isResidueModelJoint k joint → ModelSpec.observationLaw joint = law →
      (processEntropy law = ∫⁻ z, atomicEntropy (k z) ∂mR) ∧
      ∀ [Finite E], IsGreatest
        {s : ℝ≥0∞ | ∃ g : ({j : ℤ // j < 0} → E) → E, Measurable g ∧
          s = (law : Measure (Path E)) {x | g (fun j => x j) = x 0}}
        (∫⁻ z, ⨆ a : E, (k z : Measure E) {a} ∂mR)

end ArithmeticShiftLaws.SpectrumPredictionSpec
