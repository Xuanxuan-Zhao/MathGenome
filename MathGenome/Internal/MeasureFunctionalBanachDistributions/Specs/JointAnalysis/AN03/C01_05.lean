import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

open Set MeasureTheory
open scoped ENNReal

universe u

namespace Specs.JointAnalysis.AN03.C01_05

def completion_iff : Prop :=
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X) (E : Set X),
    MeasurableSet[eventuallyMeasurableSpace m (ae μ)] E ↔
      ∃ A B : Set X, MeasurableSet A ∧ MeasurableSet B ∧
        A ⊆ E ∧ E ⊆ B ∧ μ (B \ A) = 0

def completion_value : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (E A B : Set X),
    MeasurableSet A → MeasurableSet B → A ⊆ E → E ⊆ B → μ (B \ A) = 0 →
      μ.completion E = μ A ∧ μ A = μ B

def complete_extension : Prop :=
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X),
    μ.completion.IsComplete ∧ m ≤ eventuallyMeasurableSpace m (ae μ) ∧
      ∀ E : Set X, MeasurableSet E → μ.completion E = μ E

def completion_minimal : Prop :=
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X)
    (n : MeasurableSpace X) (ν : @Measure X n),
    m ≤ n → @Measure.IsComplete X n ν →
    (∀ E : Set X, MeasurableSet[m] E → ν E = μ E) →
      eventuallyMeasurableSpace m (ae μ) ≤ n ∧
        ∀ E : Set X, MeasurableSet[eventuallyMeasurableSpace m (ae μ)] E →
          ν E = μ.completion E

def outer_infimum : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (Q : Set X),
    μ.toOuterMeasure Q =
      sInf {r : ℝ≥0∞ | ∃ B : Set X, Q ⊆ B ∧ MeasurableSet B ∧ r = μ B}

def outer_completion : Prop :=
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X) [SigmaFinite μ],
    μ.toOuterMeasure.caratheodory = eventuallyMeasurableSpace m (ae μ) ∧
      ∀ E : Set X, MeasurableSet[eventuallyMeasurableSpace m (ae μ)] E →
        (@OuterMeasure.toMeasure X μ.toOuterMeasure.caratheodory μ.toOuterMeasure le_rfl) E =
          μ.completion E

end Specs.JointAnalysis.AN03.C01_05
