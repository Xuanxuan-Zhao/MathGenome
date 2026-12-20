import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimeFunctions

set_option autoImplicit false

namespace Specs.Geo0702.Causal.TemporalOrder

open SmoothManifolds.AtlasData (SmoothManifold)
open SmoothManifolds.TangentData (GlobalSmooth)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.TimeFunctions
open Set

universe u

/-- A smooth scalar with past timelike or zero gradient never decreases
between the endpoints of a future causal arc. -/
def NondecreasingOnCausalArc : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (f : GlobalSmooth S),
    HasPastTimelikeOrZeroGradient X f →
    ∀ (c : ℝ → M) (a b : ℝ), IsFutureCausalOn X.timeOrientation c a b →
      f.val (c a) ≤ f.val (c b)

/-- A temporal function increases strictly across a nonconstant future causal
arc, including when the arc is allowed to pause. -/
def StrictIncreaseOnCausalArc : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (f : GlobalSmooth S),
    IsTemporalFunction X f →
    ∀ (c : ℝ → M) (a b : ℝ), IsFutureCausalOn X.timeOrientation c a b →
      (∃ s ∈ Icc a b, ∃ t ∈ Icc a b, c s ≠ c t) →
      f.val (c a) < f.val (c b)

/-- Full range along every two-sided inextendible future causal curve makes
a temporal function a continuous Cauchy time function. -/
def TemporalWithCauchyRange : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (f : GlobalSmooth S),
    IsTemporalFunction X f → HasCauchyRange X f.val → IsCauchyTimeFunction X f.val

end Specs.Geo0702.Causal.TemporalOrder
