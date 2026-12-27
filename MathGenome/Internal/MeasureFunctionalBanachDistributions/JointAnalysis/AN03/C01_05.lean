import MathGenome.Internal.RealAnalysis.D11.Ch02.InducedOuterCompletion

open Set MeasureTheory D11.Ch02
open scoped ENNReal

universe u

namespace JointAnalysis.AN03.C01_05

theorem completion_iff :
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X) (E : Set X),
    MeasurableSet[eventuallyMeasurableSpace m (ae μ)] E ↔
      ∃ A B : Set X, MeasurableSet A ∧ MeasurableSet B ∧
        A ⊆ E ∧ E ⊆ B ∧ μ (B \ A) = 0 := by
  intro X m μ E
  exact Completion.completed_measurable_iff μ E

theorem completion_value :
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (E A B : Set X),
    MeasurableSet A → MeasurableSet B → A ⊆ E → E ⊆ B → μ (B \ A) = 0 →
      μ.completion E = μ A ∧ μ A = μ B := by
  intro X m μ E A B
  exact Completion.sandwich_value μ E A B

theorem complete_extension :
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X),
    μ.completion.IsComplete ∧ m ≤ eventuallyMeasurableSpace m (ae μ) ∧
      ∀ E : Set X, MeasurableSet E → μ.completion E = μ E := by
  intro X m μ
  exact ⟨Completion.completed_complete μ, Completion.extends_original μ⟩

theorem completion_minimal :
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X)
    (n : MeasurableSpace X) (ν : @Measure X n),
    m ≤ n → @Measure.IsComplete X n ν →
    (∀ E : Set X, MeasurableSet[m] E → ν E = μ E) →
      eventuallyMeasurableSpace m (ae μ) ≤ n ∧
        ∀ E : Set X, MeasurableSet[eventuallyMeasurableSpace m (ae μ)] E →
          ν E = μ.completion E := by
  intro X m μ n ν
  exact Completion.minimality (m := m) μ n ν

theorem outer_infimum :
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (Q : Set X),
    μ.toOuterMeasure Q =
      sInf {r : ℝ≥0∞ | ∃ B : Set X, Q ⊆ B ∧ MeasurableSet B ∧ r = μ B} := by
  intro X m μ Q
  exact InducedOuterCompletion.inducedOuterMeasure_eq_sInf μ Q

theorem outer_completion :
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X) [SigmaFinite μ],
    μ.toOuterMeasure.caratheodory = eventuallyMeasurableSpace m (ae μ) ∧
      ∀ E : Set X, MeasurableSet[eventuallyMeasurableSpace m (ae μ)] E →
        (@OuterMeasure.toMeasure X μ.toOuterMeasure.caratheodory μ.toOuterMeasure le_rfl) E =
          μ.completion E := by
  intro X m μ hμ
  exact ⟨InducedOuterCompletion.caratheodory_eq_completion μ,
    InducedOuterCompletion.measure_eq_completion μ⟩

end JointAnalysis.AN03.C01_05
