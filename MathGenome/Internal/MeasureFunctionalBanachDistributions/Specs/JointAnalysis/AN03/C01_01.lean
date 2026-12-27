import MathGenome.Internal.RealAnalysis.Specs.D11.Ch01.MeasureDefinitions

open Set MeasureTheory D11.Ch01.MeasureDefinitions
open scoped ENNReal

universe u v

namespace Specs.JointAnalysis.AN03.C01_01

def nullSetType := ∀ {X : Type u} [MeasurableSpace X], Measure X → Set X → Prop

def nullSetValue {X : Type u} [MeasurableSpace X] (μ : Measure X) (s : Set X) : Prop :=
  ∃ N, s ⊆ N ∧ MeasurableSet N ∧ μ N = 0

def sigmaAlgebra_iff : Prop :=
  ∀ {X : Type u} (A : Set (Set X)),
    (∃ m : MeasurableSpace X, ∀ s, MeasurableSet[m] s ↔ s ∈ A) ↔
      univ ∈ A ∧ (∀ s ∈ A, sᶜ ∈ A) ∧
      (∀ E : ℕ → Set X, (∀ n, E n ∈ A) → (⋃ n, E n) ∈ A)

def algebra_iff : Prop :=
  ∀ {X : Type u} (A : Set (Set X)),
    IsSetAlgebra A ↔ univ ∈ A ∧ (∀ s ∈ A, sᶜ ∈ A) ∧
      (∀ s ∈ A, ∀ t ∈ A, s ∪ t ∈ A)

def finiteUnion : Prop :=
  ∀ {X : Type u} {ι : Type v} {A : Set (Set X)}, IsSetAlgebra A →
    ∀ (I : Finset ι) (E : ι → Set X), (∀ i ∈ I, E i ∈ A) → (⋃ i ∈ I, E i) ∈ A

def trace_iff : Prop :=
  ∀ {X : Type u} [m : MeasurableSpace X] (E : Set X),
    (inferInstance : MeasurableSpace E) = m.comap (Subtype.val : E → X) ∧
    ∀ B : Set E, MeasurableSet B ↔
      ∃ A : Set X, MeasurableSet A ∧ (Subtype.val : E → X) '' B = E ∩ A

def measure_laws : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X), μ ∅ = 0 ∧
    ∀ {ι : Type v} [Countable ι] (E : ι → Set X), (∀ i, MeasurableSet (E i)) →
      (Pairwise fun i j => Disjoint (E i) (E j)) →
      μ (⋃ i, E i) = ∑' i, μ (E i)

def measure_correspondence : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (p : SourceMeasure X),
    ∃! μ : Measure X, ∀ (s : Set X) (hs : MeasurableSet s), μ s = p.value ⟨s, hs⟩

def finite_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X), IsFiniteMeasure μ ↔ μ univ < ∞

def sigmaFinite_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X),
    SigmaFinite μ ↔ ∃ E : ℕ → Set X,
      (∀ n, MeasurableSet (E n) ∧ μ (E n) < ∞) ∧ (⋃ n, E n) = univ

def exhaustion_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X),
    SigmaFinite μ ↔ ∃ E : ℕ → Set X, Monotone E ∧
      (∀ n, MeasurableSet (E n) ∧ μ (E n) < ∞) ∧ (⋃ n, E n) = univ

def null_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (s : Set X),
    (∃ N, s ⊆ N ∧ MeasurableSet N ∧ μ N = 0) ↔ μ s = 0

def complete_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X),
    μ.IsComplete ↔ ∀ s, (∃ N, s ⊆ N ∧ MeasurableSet N ∧ μ N = 0) → MeasurableSet s

end Specs.JointAnalysis.AN03.C01_01
