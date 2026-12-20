import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

set_option autoImplicit false

namespace Specs.Geo0702.Causal.VolumeOrder

open SmoothManifolds.AtlasData (SmoothManifold)
open Specs.Geo0702.Causal.Conventions (Spacetime)
open Specs.Geo0702.Causal.GlobalHyperbolicity Specs.Geo0702.Causal.Relations
open MeasureTheory

universe u

/-- The real logarithm of the ratio of chronological past and future volumes. -/
noncomputable def logVolumeRatioValue {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (X : Spacetime S)
    (μ : @Measure M (borel M)) (p : M) : ℝ :=
  Real.log ((μ (chronologicalPast X p)).toReal / (μ (chronologicalFuture X p)).toReal)

abbrev LogVolumeRatioType := type_of% (@logVolumeRatioValue)

/-- Causal reachability on a strongly causal spacetime is antisymmetric. -/
def CausalAntisymmetric : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), StronglyCausal X → ∀ {p q : M},
      CausalReachable X p q → CausalReachable X q p → p = q

/-- The volume comparison uses finiteness and positivity on nonempty opens,
both of which hold for the finite smooth positive measures in D02.13. -/
def ChronologicalVolumeStrict : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    letI : MeasurableSpace M := borel M
    ∀ (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {p q : M},
      CausalReachable X p q → p ≠ q →
      (μ (chronologicalPast X p)).toReal < (μ (chronologicalPast X q)).toReal ∧
      (μ (chronologicalFuture X q)).toReal < (μ (chronologicalFuture X p)).toReal

/-- The volume time strictly increases between distinct causally related points. -/
def LogVolumeRatioStrict : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    letI : MeasurableSpace M := borel M
    ∀ (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {p q : M},
      CausalReachable X p q → p ≠ q → logVolumeRatioValue X μ p < logVolumeRatioValue X μ q

end Specs.Geo0702.Causal.VolumeOrder
