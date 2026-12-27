import Mathlib.MeasureTheory.Measure.OuterMeasure
import Mathlib.MeasureTheory.Measure.NullMeasurable

open Set MeasureTheory
open scoped ENNReal

universe u

namespace Specs.JointAnalysis.AN03.C01_03

def outerMeasure_iff : Prop :=
  ∀ {X : Type u} (f : Set X → ℝ≥0∞),
    (∃ m : OuterMeasure X, ∀ A, m A = f A) ↔
      f ∅ = 0 ∧ Monotone f ∧
        ∀ E : ℕ → Set X, f (⋃ n, E n) ≤ ∑' n, f (E n)

def splitting_iff : Prop :=
  ∀ {X : Type u} (m : OuterMeasure X) (A : Set X),
    MeasurableSet[m.caratheodory] A ↔ ∀ Q : Set X, m Q = m (Q ∩ A) + m (Q \ A)

def complete_restriction : Prop :=
  ∀ {X : Type u} (m : OuterMeasure X),
    letI : MeasurableSpace X := m.caratheodory
    let μ := m.toMeasure (le_refl m.caratheodory)
    (∀ A : Set X, MeasurableSet A → μ A = m A) ∧ μ.IsComplete

def measurable_of_null : Prop :=
  ∀ {X : Type u} (m : OuterMeasure X) (A : Set X),
    m A = 0 → MeasurableSet[m.caratheodory] A

end Specs.JointAnalysis.AN03.C01_03
