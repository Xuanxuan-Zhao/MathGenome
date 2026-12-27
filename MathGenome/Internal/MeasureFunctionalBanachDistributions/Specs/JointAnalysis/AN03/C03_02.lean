import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_01

open MeasureTheory Set
open scoped ENNReal

universe u v
namespace Specs.JointAnalysis.AN03.C03_02

def hahn : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (ν : SignedMeasure X),
    ∃ P N : Set X, (MeasurableSet P ∧ ∀ A, MeasurableSet A → A ⊆ P → 0 ≤ ν A) ∧
      (MeasurableSet N ∧ ∀ B, MeasurableSet B → B ⊆ N → ν B ≤ 0) ∧
      Disjoint P N ∧ P ∪ N = univ

def jordan : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (ν : SignedMeasure X),
    ∃ μ η : Measure X, IsFiniteMeasure μ ∧ IsFiniteMeasure η ∧ μ ⟂ₘ η ∧
      (∀ E, MeasurableSet E → ν E = (μ E).toReal - (η E).toReal) ∧
      ν.variation = μ + η ∧
      (∀ P N : Set X,
        (MeasurableSet P ∧ ∀ A, MeasurableSet A → A ⊆ P → 0 ≤ ν A) →
        (MeasurableSet N ∧ ∀ B, MeasurableSet B → B ⊆ N → ν B ≤ 0) →
        Disjoint P N → P ∪ N = univ → ∀ E, MeasurableSet E →
          (μ E).toReal = ν (E ∩ P) ∧ (η E).toReal = -ν (E ∩ N)) ∧
      (∀ a b : Measure X, IsFiniteMeasure a → IsFiniteMeasure b → a ⟂ₘ b →
        (∀ E, MeasurableSet E → ν E = (a E).toReal - (b E).toReal) →
        a = μ ∧ b = η)

def complex_parts : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (ν : ComplexMeasure X),
    (∃ r i : SignedMeasure X, ∀ E : Set X, r E = (ν E).re ∧ i E = (ν E).im) ∧
      IsFiniteMeasure ν.variation

def variation_laws : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {K : Type v} [NormedAddCommGroup K]
    (ν : VectorMeasure X K),
    ν.variation ∅ = 0 ∧ (∀ E : Set X, 0 ≤ ν.variation E) ∧
      ∀ E : ℕ → Set X, (∀ i, MeasurableSet (E i)) →
        (Pairwise fun i j => Disjoint (E i) (E j)) →
        ν.variation (⋃ i, E i) = ∑' i, ν.variation (E i)

end Specs.JointAnalysis.AN03.C03_02
