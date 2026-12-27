import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Variation
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch14.ScalarInterfaces
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

open MeasureTheory D11.Ch14.ScalarInterfaces
open scoped ENNReal

universe u v
namespace Specs.JointAnalysis.AN03.C03_01

def SingularType := ∀ {X : Type u} [MeasurableSpace X] {K : Type v}
  [NormedAddCommGroup K], VectorMeasure X K → Measure X → Prop

def SingularValue {X : Type u} [MeasurableSpace X] {K : Type v}
    [NormedAddCommGroup K] (ν : VectorMeasure X K) (μ : Measure X) : Prop :=
  ∃ N : Set X, MeasurableSet N ∧ μ N = 0 ∧ ν.variation Nᶜ = 0

def signed_correspondence : Prop :=
  ∀ {X : Type u} [MeasurableSpace X]
    (p : SourceScalarMeasure X ℝ),
    ∃! ν : SignedMeasure X, ∀ (A : Set X) (h : MeasurableSet A), ν A = p.value ⟨A,h⟩

def complex_correspondence : Prop :=
  ∀ {X : Type u} [MeasurableSpace X]
    (p : SourceScalarMeasure X ℂ),
    ∃! ν : ComplexMeasure X, ∀ (A : Set X) (h : MeasurableSet A), ν A = p.value ⟨A,h⟩

def scalar_laws : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {K : Type v} [NormedAddCommGroup K]
    (ν : VectorMeasure X K),
    ν ∅ = 0 ∧ ∀ A : ℕ → Set X, (∀ i, MeasurableSet (A i)) →
      (Pairwise fun i j => Disjoint (A i) (A j)) →
      HasSum (fun i => ν (A i)) (ν (⋃ i, A i))

def variation_partition : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {K : Type v} [NormedAddCommGroup K]
    (ν : VectorMeasure X K) (A : Set X) (h : MeasurableSet A),
    ν.variation A = ⨆ P : Finpartition (⟨A,h⟩ : Subtype MeasurableSet),
      ∑ B ∈ P.parts, ENNReal.ofReal ‖ν B‖

def variation_null_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {K : Type v} [NormedAddCommGroup K]
    (ν : VectorMeasure X K) (A : Set X) (h : MeasurableSet A),
    ν.variation A = 0 ↔ ∀ B, MeasurableSet B → B ⊆ A → ν B = 0

def singular_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {K : Type v} [NormedAddCommGroup K]
    (ν : VectorMeasure X K) (μ : Measure X),
    ν.variation ⟂ₘ μ ↔ ∃ N : Set X, MeasurableSet N ∧ μ N = 0 ∧ ν.variation Nᶜ = 0

def absolutelyContinuous_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {K : Type v} [NormedAddCommGroup K]
    (ν : VectorMeasure X K) (μ : Measure X),
    ν.variation ≪ μ ↔ ∀ A, MeasurableSet A → μ A = 0 → ν A = 0

end Specs.JointAnalysis.AN03.C03_01
