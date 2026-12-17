import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.QuotientRotation

open Filter Function MeasureTheory
open ShiftLimits.ProcessSpec

namespace ArithmeticShiftLaws.MixingCriterionSpec

/-- Mixing in the sense of convergence of correlations of measurable events. -/
def Mixing {Ω : Type*} [MeasurableSpace Ω] (T : Ω → Ω) (μ : Measure Ω) : Prop :=
  MeasurePreserving T μ μ ∧
    ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => μ (A ∩ (T^[n]) ⁻¹' B)) atTop (nhds (μ A * μ B))

/-- A product law on a two-sided path, and its independent square, are mixing. -/
def iidMixingStatement.{u} : Prop :=
  ∀ {E : Type u} [MeasurableSpace E] (ν : ProbabilityMeasure E),
    let μ := (iid ν : Measure (Path E))
    Mixing shift μ ∧ Mixing (fun xy : Path E × Path E => (shift xy.1, shift xy.2)) (μ.prod μ)

/-- Among ergodic model laws, total ergodicity and weak mixing are both
equivalent to having iid sites. -/
def mixingCriterionStatement.{u,v} : Prop :=
  ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] (law : ProcessLaw E),
    ModelSpec.isModelLaw.{u,v} law → ConditionalLawSpec.isErgodicValue law →
    (ConditionalLawSpec.isTotallyErgodicValue law ↔ ∃ ν : ProbabilityMeasure E, law = iid ν) ∧
    (ConditionalLawSpec.isWeaklyMixingValue law ↔ ∃ ν : ProbabilityMeasure E, law = iid ν)

end ArithmeticShiftLaws.MixingCriterionSpec
