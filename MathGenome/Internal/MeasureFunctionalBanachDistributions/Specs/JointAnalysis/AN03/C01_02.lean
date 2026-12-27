import Mathlib.MeasureTheory.Measure.Continuity

open Set MeasureTheory Filter MeasurableSpace
open scoped ENNReal Topology

universe u

namespace Specs.JointAnalysis.AN03.C01_02

def continuity_from_below : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (E : ℕ → Set X) (A : Set X),
    (∀ n, MeasurableSet (E n)) → Monotone E → (⋃ n, E n) = A →
    Monotone (fun n => μ (E n)) ∧ (⨆ n, μ (E n)) = μ A ∧
      Tendsto (fun n => μ (E n)) atTop (𝓝 (μ A))

def continuity_from_above : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (E : ℕ → Set X) (A : Set X),
    (∀ n, MeasurableSet (E n)) → Antitone E → (⋂ n, E n) = A →
    (∃ j, μ (E j) < ∞) →
    Antitone (fun n => μ (E n)) ∧ (⨅ n, μ (E n)) = μ A ∧
      Tendsto (fun n => μ (E n)) atTop (𝓝 (μ A))

def agreement_on_generators : Prop :=
  ∀ {X : Type u} [m : MeasurableSpace X] (μ ν : Measure X) (P : Set (Set X)),
    generateFrom P ≤ m → (∀ s ∈ P, ∀ t ∈ P, s ∩ t ∈ P) →
    (∀ s ∈ P, μ s = ν s) → ∀ E : ℕ → Set X, (∀ n, E n ∈ P) →
    Monotone E → (⋃ n, E n) = univ → (∀ n, μ (E n) < ∞) →
    ∀ A, MeasurableSet[generateFrom P] A → μ A = ν A

end Specs.JointAnalysis.AN03.C01_02
