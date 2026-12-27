import MathGenome.Internal.RealAnalysis.D11.Ch02.Caratheodory

open D11.Ch02.Caratheodory
open Set MeasureTheory
open scoped ENNReal

universe u

namespace JointAnalysis.AN03.C01_03

theorem outerMeasure_iff :
  ∀ {X : Type u} (f : Set X → ℝ≥0∞),
    (∃ m : OuterMeasure X, ∀ A, m A = f A) ↔
      f ∅ = 0 ∧ Monotone f ∧
        ∀ E : ℕ → Set X, f (⋃ n, E n) ≤ ∑' n, f (E n) := D11.Ch02.OuterCover.axioms_iff

theorem splitting_iff :
  ∀ {X : Type u} (m : OuterMeasure X) (A : Set X),
    MeasurableSet[m.caratheodory] A ↔ ∀ Q : Set X, m Q = m (Q ∩ A) + m (Q \ A) := by
  intro X m A
  exact (measurableSet_iff m A).trans (D11.Ch02.Caratheodory.splitting_iff m A)

theorem complete_restriction :
  ∀ {X : Type u} (m : OuterMeasure X),
    letI : MeasurableSpace X := m.caratheodory
    let μ := m.toMeasure (le_refl m.caratheodory)
    (∀ A : Set X, MeasurableSet A → μ A = m A) ∧ μ.IsComplete := by
  intro X m
  exact ⟨measure_apply m, measure_isComplete m⟩

theorem measurable_of_null :
  ∀ {X : Type u} (m : OuterMeasure X) (A : Set X),
    m A = 0 → MeasurableSet[m.caratheodory] A := by
  intro X m A hA
  exact (null_subset m A A hA (Subset.refl A)).1

end JointAnalysis.AN03.C01_03
