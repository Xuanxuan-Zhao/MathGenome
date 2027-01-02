import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Samples
import Mathlib.Analysis.Convex.Combination

namespace PC2D1.TOP01.SampleAverage
universe u v
open scoped Classical Topology

noncomputable def average {X : Type u} [MetricSpace X] {A : Set X}
    (φ : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ)) Set.univ) (sample : ↥(Aᶜ) → A)
    {L : Type v} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    (f : C(↥A, L)) (x : X) : L :=
  if h : x ∈ A then f ⟨x, h⟩ else
    let y : ↥(Aᶜ) := ⟨x, h⟩
    ∑ i ∈ φ.finsupport y, φ i y • f (sample i)

namespace Expected

def averageType := ∀ {X : Type u} [MetricSpace X] {A : Set X}
    (φ : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ)) Set.univ) (sample : ↥(Aᶜ) → A)
    {L : Type v} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L], C(↥A, L) → X → L

def on_set : Prop :=
  ∀ {X : Type u} [MetricSpace X] {A : Set X}
    (φ : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ)) Set.univ) (sample : ↥(Aᶜ) → A)
    {L : Type v} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    (f : C(↥A, L)), ∀ a : A, average φ sample f a.val = f a

def outside : Prop :=
  ∀ {X : Type u} [MetricSpace X] {A : Set X}
    (φ : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ)) Set.univ) (sample : ↥(Aᶜ) → A)
    {L : Type v} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    (f : C(↥A, L)), ∀ y : ↥(Aᶜ), average φ sample f y.val =
      ∑ i ∈ φ.finsupport y, φ i y • f (sample i)

def local_sum : Prop :=
  ∀ {X : Type u} [MetricSpace X] {A : Set X}
    (φ : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ)) Set.univ) (sample : ↥(Aᶜ) → A)
    {L : Type v} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    (f : C(↥A, L)), ∀ x : ↥(Aᶜ), ∀ᶠ y in 𝓝 x,
      average φ sample f y.val = ∑ i ∈ φ.fintsupport x, φ i y • f (sample i)

def continuous_compl : Prop :=
  ∀ {X : Type u} [MetricSpace X] {A : Set X}
    (φ : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ)) Set.univ) (sample : ↥(Aᶜ) → A)
    {L : Type v} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L] [ContinuousAdd L] [ContinuousSMul ℝ L]
    (f : C(↥A, L)), ContinuousOn (average φ sample f) Aᶜ

def range_subset : Prop :=
  ∀ {X : Type u} [MetricSpace X] {A : Set X}
    (φ : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ)) Set.univ) (sample : ↥(Aᶜ) → A)
    {L : Type v} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    (f : C(↥A, L)), Set.range (average φ sample f) ⊆ convexHull ℝ (Set.range f)

end Expected
end PC2D1.TOP01.SampleAverage
