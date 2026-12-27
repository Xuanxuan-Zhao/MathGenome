import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs

open MeasureTheory Filter Set
open scoped ENNReal Topology

universe u v
namespace Specs.JointAnalysis.AN03.Variation

def OrderedAdditiveType := ∀ {X : Type u} [MeasurableSpace X] {E : Type v}
  [NormedAddCommGroup E], (Set X → E) → Prop

def OrderedAdditiveValue {X : Type u} [MeasurableSpace X] {E : Type v}
    [NormedAddCommGroup E] (m : Set X → E) : Prop :=
  ∀ A : ℕ → Set X, (∀ i, MeasurableSet (A i)) →
    (Pairwise fun i j => Disjoint (A i) (A j)) →
    Tendsto (fun n => ∑ i ∈ Finset.range n, m (A i)) atTop (𝓝 (m (⋃ i, A i)))

def AbsolutelyContinuousType := ∀ {X : Type u} [MeasurableSpace X] {E : Type v}
  [NormedAddCommGroup E], VectorMeasure X E → Measure X → Prop

def AbsolutelyContinuousValue {X : Type u} [MeasurableSpace X] {E : Type v}
    [NormedAddCommGroup E] (m : VectorMeasure X E) (μ : Measure X) : Prop :=
  ∀ A, MeasurableSet A → μ A = 0 → m A = 0

def BoundedVariationType := ∀ {X : Type u} [MeasurableSpace X] {E : Type v}
  [NormedAddCommGroup E], VectorMeasure X E → Prop

def BoundedVariationValue {X : Type u} [MeasurableSpace X] {E : Type v}
    [NormedAddCommGroup E] (m : VectorMeasure X E) : Prop :=
  m.variation univ < ∞

def ordered_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    [CompleteSpace E] (m : Set X → E), OrderedAdditiveValue m ↔
      ∃! ν : VectorMeasure X E, ∀ A, MeasurableSet A → ν A = m A

def off_measurable : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (m : VectorMeasure X E) (A : Set X), ¬MeasurableSet A → m A = 0

def partition_formula : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (m : VectorMeasure X E) (A : Set X) (h : MeasurableSet A),
    m.variation A = ⨆ P : Finpartition (⟨A,h⟩ : Subtype MeasurableSet),
      ∑ B ∈ P.parts, ENNReal.ofReal ‖m B‖

end Specs.JointAnalysis.AN03.Variation
