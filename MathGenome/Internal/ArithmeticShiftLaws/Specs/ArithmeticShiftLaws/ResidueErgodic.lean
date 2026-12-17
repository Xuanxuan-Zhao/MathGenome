import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Model
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueLimits

open MeasureTheory ShiftLimits.ProcessSpec

namespace ArithmeticShiftLaws.ResidueErgodicSpec

universe u v

/-- The residue and position law extends to an actual background limit with no frequencies. -/
def emptyFrequencyBackgroundStatement : Prop :=
  BackgroundSpec.IsAllowedBackground
    (ResidueSpecs.residuePositionLawValue.map
      (fun x => (x.1, x.2, (fun (_ : ℤ) (i : PEmpty.{v + 1}) => PEmpty.elim i))))

/-- Every measurable residue kernel admits the conditional product sampling over Haar. -/
def residueSamplingExistsStatement : Prop :=
  ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E]
    (k : ResidueSpecs.profiniteIntValue → ProbabilityMeasure E), Measurable k →
    ∃ joint, ModelSpec.isResidueModelJoint k joint

/-- Every observed residue sampling law is ergodic and belongs to the full model. -/
def residueSamplingErgodicStatement : Prop :=
  ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] (law : ProcessLaw E),
    ModelSpec.isResidueModelLaw law →
    ConditionalLawSpec.isErgodicValue law ∧ ModelSpec.isModelLaw.{u, v} law

end ArithmeticShiftLaws.ResidueErgodicSpec
