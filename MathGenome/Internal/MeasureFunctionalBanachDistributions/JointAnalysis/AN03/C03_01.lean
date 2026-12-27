import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.OrderedAdditivity
import MathGenome.Internal.RealAnalysis.D11.Ch14.TotalVariation

open MeasureTheory D11.Ch14.ScalarInterfaces
open scoped ENNReal

universe u v
namespace JointAnalysis.AN03.C03_01

def Singular {X : Type u} [MeasurableSpace X] {K : Type v}
    [NormedAddCommGroup K] (ν : VectorMeasure X K) (μ : Measure X) : Prop :=
  μ ⟂ₘ ν.variation

theorem signed_correspondence {X : Type u} [MeasurableSpace X]
    (p : SourceScalarMeasure X ℝ) :
    ∃! ν : SignedMeasure X, ∀ (A : Set X) (h : MeasurableSet A), ν A = p.value ⟨A,h⟩ :=
  scalar_correspondence p

theorem complex_correspondence {X : Type u} [MeasurableSpace X]
    (p : SourceScalarMeasure X ℂ) :
    ∃! ν : ComplexMeasure X, ∀ (A : Set X) (h : MeasurableSet A), ν A = p.value ⟨A,h⟩ :=
  scalar_correspondence p

theorem scalar_laws {X : Type u} [MeasurableSpace X] {K : Type v} [NormedAddCommGroup K]
    (ν : VectorMeasure X K) :
    ν ∅ = 0 ∧ ∀ A : ℕ → Set X, (∀ i, MeasurableSet (A i)) →
      (Pairwise fun i j => Disjoint (A i) (A j)) →
      HasSum (fun i => ν (A i)) (ν (⋃ i, A i)) :=
  ⟨ν.empty, scalar_countable_additivity ν⟩

theorem variation_partition {X : Type u} [MeasurableSpace X] {K : Type v} [NormedAddCommGroup K]
    (ν : VectorMeasure X K) (A : Set X) (h : MeasurableSet A) :
    ν.variation A = ⨆ P : Finpartition (⟨A,h⟩ : Subtype MeasurableSet),
      ∑ B ∈ P.parts, ENNReal.ofReal ‖ν B‖ :=
  Variation.partition_formula ν A h

theorem variation_null_iff {X : Type u} [MeasurableSpace X] {K : Type v} [NormedAddCommGroup K]
    (ν : VectorMeasure X K) (A : Set X) (h : MeasurableSet A) :
    ν.variation A = 0 ↔ ∀ B, MeasurableSet B → B ⊆ A → ν B = 0 :=
  D11.Ch14.TotalVariation.totalVariation_null_iff ν A h

theorem singular_iff {X : Type u} [MeasurableSpace X] {K : Type v} [NormedAddCommGroup K]
    (ν : VectorMeasure X K) (μ : Measure X) :
    ν.variation ⟂ₘ μ ↔ ∃ N : Set X, MeasurableSet N ∧ μ N = 0 ∧ ν.variation Nᶜ = 0 :=
  ⟨fun h => Measure.MutuallySingular.symm h, fun h =>
    (show μ ⟂ₘ ν.variation from h).symm⟩

theorem absolutelyContinuous_iff {X : Type u} [MeasurableSpace X] {K : Type v} [NormedAddCommGroup K]
    (ν : VectorMeasure X K) (μ : Measure X) :
    ν.variation ≪ μ ↔ ∀ A, MeasurableSet A → μ A = 0 → ν A = 0 :=
  by
    constructor
    · intro h A hA hz
      exact (variation_null_iff ν A hA).mp (h hz) A hA (Set.Subset.refl A)
    · intro h
      apply Measure.AbsolutelyContinuous.mk
      intro A hA hz
      exact (variation_null_iff ν A hA).mpr fun B hB hBA =>
        h B hB (measure_mono_null hBA hz)

end JointAnalysis.AN03.C03_01
