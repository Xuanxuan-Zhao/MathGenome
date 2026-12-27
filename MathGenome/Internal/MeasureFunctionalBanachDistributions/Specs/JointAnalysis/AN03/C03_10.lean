import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.OrderedAdditivity
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

open MeasureTheory
open scoped ENNReal

universe u v
namespace Specs.JointAnalysis.AN03.C03_10

def partition : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (m : VectorMeasure X E) (A : Set X) (h : MeasurableSet A),
    m.variation A = ⨆ P : Finpartition (⟨A,h⟩ : Subtype MeasurableSet),
      ∑ B ∈ P.parts, ENNReal.ofReal ‖m B‖

def countable_additivity : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (m : VectorMeasure X E) (A : ℕ → Set X), (∀ i, MeasurableSet (A i)) →
    (Pairwise fun i j => Disjoint (A i) (A j)) →
    m.variation (⋃ i, A i) = ∑' i, m.variation (A i)

def domination : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (m : VectorMeasure X E) (A : Set X), ENNReal.ofReal ‖m A‖ ≤ m.variation A

def absolutelyContinuous_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (m : VectorMeasure X E) (μ : Measure X),
    Variation.AbsolutelyContinuousValue m μ ↔ m.variation ≪ μ

def boundedVariation_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (m : VectorMeasure X E), Variation.BoundedVariationValue m ↔ m.variation Set.univ < ∞

end Specs.JointAnalysis.AN03.C03_10
