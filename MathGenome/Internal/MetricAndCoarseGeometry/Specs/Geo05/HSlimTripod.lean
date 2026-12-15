import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HTripod

/-! The quantitative equivalence between slim triangles and bounded tripod fibers in D01.01. -/

namespace Geo05.HSlimTripodSpec

universe u

open SegmentSpec HSlimSpec HTripodSpec

/-- Slimness with constant `δ` gives tripod fibers of diameter at most `6 * δ`. -/
def uniformTripodFiberBound_of_uniformlySlim : Prop :=
  ∀ {X : Type u} [MetricSpace X], Geodesic X → ∀ δ : ℝ,
    UniformlySlim X δ → UniformTripodFiberBound X (6 * δ)

/-- A diameter bound on the tripod fibers is also a slimness constant. -/
def uniformlySlim_of_uniformTripodFiberBound : Prop :=
  ∀ {X : Type u} [MetricSpace X] (τ : ℝ),
    UniformTripodFiberBound X τ → UniformlySlim X τ

end Geo05.HSlimTripodSpec
