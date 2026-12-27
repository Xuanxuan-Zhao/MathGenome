import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Variation

open MeasureTheory

universe u v
namespace Specs.JointAnalysis.AN03.OrderedAdditivity

def ordered_iff_existsUnique : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    [CompleteSpace E] (m : Set X → E), (∀ A, ¬MeasurableSet A → m A = 0) →
      (Variation.OrderedAdditiveValue m ↔ ∃! ν : VectorMeasure X E, ∀ A, ν A = m A)

end Specs.JointAnalysis.AN03.OrderedAdditivity
