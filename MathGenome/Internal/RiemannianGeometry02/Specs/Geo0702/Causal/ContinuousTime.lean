import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimeFunctions
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.VolumeContinuity
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.VolumeOrder

set_option autoImplicit false

namespace Specs.Geo0702.Causal.ContinuousTime

open SmoothManifolds.AtlasData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.Relations Specs.Geo0702.Causal.TimeFunctions
open Specs.Geo0702.Causal.VolumeContinuity Specs.Geo0702.Causal.VolumeOrder
open MeasureTheory Filter Set
open scoped Topology

universe u

/-- Both chronological volumes at the ends of a two-sided inextendible causal curve.
The ends are indexed by the original parameter interval, even for bounded intervals. -/
def VolumeEndBehavior : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    letI : MeasurableSpace M := borel M
    ∀ (μ : Measure M) [IsFiniteMeasure μ], HasSmoothPositiveDensity S μ →
    ∀ (c : ℝ → M) (I : Set ℝ), IsInextendibleFutureCausal X c I →
      Tendsto (fun s : I => (μ (chronologicalFuture X (c s))).toReal) atTop (𝓝 0) ∧
      Tendsto (fun s : I => (μ (chronologicalPast X (c s))).toReal) atBot (𝓝 0) ∧
      (∃ L : ℝ, 0 < L ∧
        ∀ᶠ s : I in atTop, L ≤ (μ (chronologicalPast X (c s))).toReal) ∧
      (∃ L : ℝ, 0 < L ∧
        ∀ᶠ s : I in atBot, L ≤ (μ (chronologicalFuture X (c s))).toReal)

/-- The logarithmic volume ratio is a continuous Cauchy time, with the two
infinite limits on every two-sided inextendible future causal curve. -/
def VolumeCauchyTime : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    letI : MeasurableSpace M := borel M
    ∀ (μ : Measure M) [IsFiniteMeasure μ], HasSmoothPositiveDensity S μ →
      IsCauchyTimeFunction X (logVolumeRatioValue X μ) ∧
      ∀ (c : ℝ → M) (I : Set ℝ), IsInextendibleFutureCausal X c I →
        Tendsto (fun s : I => logVolumeRatioValue X μ (c s)) atTop atTop ∧
        Tendsto (fun s : I => logVolumeRatioValue X μ (c s)) atBot atBot

/-- A globally hyperbolic spacetime admits such a time obtained from a finite
Borel measure with a smooth strictly positive density. -/
def ExistsVolumeCauchyTime : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    letI : MeasurableSpace M := borel M
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ HasSmoothPositiveDensity S μ ∧
      IsCauchyTimeFunction X (logVolumeRatioValue X μ)

end Specs.Geo0702.Causal.ContinuousTime
