import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCD
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MContinuousWeights
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Specs.Geo05.MCDContinuous

open _root_.Geo05.Specs.MCD
open MContinuousWeights

universe u v w

/-- An intrinsic diameter bound is preserved in a common Hausdorff realization. -/
def diameter_le_of_hausdorff : Prop :=
  ∀ {Xj : ℕ → Type u} {X : Type v} {Z : Type w}
    [∀ j, MetricSpace (Xj j)] [MetricSpace X] [MetricSpace Z]
    [∀ j, CompactSpace (Xj j)] [CompactSpace X]
    [∀ j, Nonempty (Xj j)] [Nonempty X]
    {ij : ∀ j, Xj j → Z} {i : X → Z},
    (∀ j, Isometry (ij j)) → Isometry i →
    Tendsto (fun j => Metric.hausdorffDist (Set.range (ij j)) (Set.range i))
      atTop (𝓝 0) →
    ∀ L : ℝ, (∀ j, Metric.diam (Set.univ : Set (Xj j)) ≤ L) →
      Metric.diam (Set.univ : Set X) ≤ L

/-- In a compact common realization, the limit has a CD plan for each pair of
normalized restrictions of positive continuous ambient densities. -/
def exists_plan : Prop :=
  ∀ {Xj : ℕ → Type u} {X : Type v} {Z : Type w}
    [∀ j, MetricSpace (Xj j)] [MetricSpace X] [MetricSpace Z]
    [∀ j, MeasurableSpace (Xj j)] [MeasurableSpace X] [MeasurableSpace Z]
    [∀ j, BorelSpace (Xj j)] [BorelSpace X] [BorelSpace Z]
    [∀ j, CompactSpace (Xj j)] [CompactSpace X] [CompactSpace Z]
    {ij : ∀ j, Xj j → Z} {i : X → Z}
    (_hj : ∀ j, Isometry (ij j)) (hi : Isometry i)
    (mj : ∀ j, ProbabilityMeasure (Xj j)) (m : ProbabilityMeasure X)
    (K N : ℝ),
    Tendsto (fun j => Metric.hausdorffDist (Set.range (ij j)) (Set.range i))
      atTop (𝓝 0) →
    Tendsto (fun j => (mj j).map (ij j)) atTop (𝓝 (m.map i)) →
    _root_.Geo05.SegmentSpec.Geodesic X → m.toMeasure.IsOpenPosMeasure → 1 < N →
    (∀ j, cdValue K N (mj j)) →
    (0 < K → ∃ L : ℝ, ENNReal.ofReal L < MDistortion.DValue K N ∧
      ∀ j, Metric.diam (Set.univ : Set (Xj j)) ≤ L) →
    ∀ (f₀ f₁ : C(Z, ℝ)) (hf₀ : ∀ z, 0 < f₀ z) (hf₁ : ∀ z, 0 < f₁ z),
      ∃ plan : _root_.Geo05.Specs.MPaths.dynamicalPlanValue X,
        isCDPlanValue K N m
          (normalizedLaw m ⟨f₀ ∘ i, f₀.continuous.comp hi.continuous⟩ (fun x => hf₀ (i x)))
          (normalizedLaw m ⟨f₁ ∘ i, f₁.continuous.comp hi.continuous⟩ (fun x => hf₁ (i x)))
          plan

end Specs.Geo05.MCDContinuous
