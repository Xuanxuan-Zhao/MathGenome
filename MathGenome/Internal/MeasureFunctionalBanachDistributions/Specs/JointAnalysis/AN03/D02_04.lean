import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D02_02
import Mathlib.MeasureTheory.Measure.Count

open Set MeasureTheory
namespace Specs.JointAnalysis.AN03.D02_04
open D02_01
universe u

def twoLayers : Prop :=
  ∀ (I : Type u) [Uncountable I],
    ∃ (_m : MeasurableSpace (Bool × I)) (μ : Measure (Bool × I)),
      (∀ A, MeasurableSet A ↔ {i : I | ¬ ((false, i) ∈ A ↔ (true, i) ∈ A)}.Countable) ∧
      (∀ A, MeasurableSet A → μ A = ↑({i : I | (false, i) ∈ A}.encard)) ∧
      μ.IsComplete ∧ localizableValue μ ∧ ¬ locallyDeterminedValue μ ∧
      ¬ strictlyLocalizableValue μ

def existsExample : Prop :=
  ∃ (X : Type) (_m : MeasurableSpace X) (μ : Measure X),
    μ.IsComplete ∧ localizableValue μ ∧ ¬ strictlyLocalizableValue μ

end Specs.JointAnalysis.AN03.D02_04
