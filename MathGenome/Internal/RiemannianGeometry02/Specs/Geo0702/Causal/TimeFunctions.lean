import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Relations

set_option autoImplicit false

namespace Specs.Geo0702.Causal.TimeFunctions

open _root_.SmoothManifolds.AtlasData (SmoothManifold)
open _root_.SmoothManifolds.TangentData (GlobalSmooth)
open _root_.Geo0701.PseudoMetricData.Specs (gradient)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Set Function

universe u

variable {M : Type u} [TopologicalSpace M]

/-- The two parameterized paths have a common ordered trace.
Nondecreasing surjections allow either parameterization to pause. -/
def SameOrientedCurve (c : ℝ → M) (I : Set ℝ) (d : ℝ → M) (J : Set ℝ) : Prop :=
  ∃ (L : Set ℝ) (_ : OrdConnected L) (e : L → M) (α : I → L) (β : J → L),
    Continuous e ∧
    Continuous α ∧ Monotone α ∧ Surjective α ∧
    Continuous β ∧ Monotone β ∧ Surjective β ∧
    (∀ t : I, c t = e (α t)) ∧ (∀ t : J, d t = e (β t))

variable {n : ℕ} {S : SmoothManifold n .euclidean M}

/-- A future extension has the given curve as an initial portion after
reparameterization, with a nonconstant portion strictly after the cut.
The cut can be included in the matched portion when the endpoint is attained. -/
def HasFutureCausalExtension (X : Spacetime S) (c : ℝ → M) (I : Set ℝ) : Prop :=
  ∃ (d : ℝ → M) (J : Set ℝ) (s : ℝ), IsFutureCausalOnInterval X.timeOrientation d J ∧
    s ∈ J ∧
    (SameOrientedCurve c I d (J ∩ Iio s) ∨ SameOrientedCurve c I d (J ∩ Iic s)) ∧
    ∃ v ∈ J, ∃ w ∈ J, s < v ∧ v < w ∧ d v ≠ d w

/-- A past extension has the given curve as a final portion after
reparameterization, with a nonconstant portion strictly before the cut. -/
def HasPastCausalExtension (X : Spacetime S) (c : ℝ → M) (I : Set ℝ) : Prop :=
  ∃ (d : ℝ → M) (J : Set ℝ) (s : ℝ), IsFutureCausalOnInterval X.timeOrientation d J ∧
    s ∈ J ∧
    (SameOrientedCurve c I d (J ∩ Ioi s) ∨ SameOrientedCurve c I d (J ∩ Ici s)) ∧
    ∃ v ∈ J, ∃ w ∈ J, v < w ∧ w < s ∧ d v ≠ d w

/-- A future causal curve on a nonempty real interval has neither extension. -/
def IsInextendibleFutureCausal (X : Spacetime S) (c : ℝ → M) (I : Set ℝ) : Prop :=
  I.Nonempty ∧ IsFutureCausalOnInterval X.timeOrientation c I ∧
    ¬ HasFutureCausalExtension X c I ∧ ¬ HasPastCausalExtension X c I

/-- Time increases strictly between distinct causally ordered events. -/
def IsTimeFunction (X : Spacetime S) (t : M → ℝ) : Prop :=
  Continuous t ∧ ∀ p q : M, CausalReachable X p q → p ≠ q → t p < t q

/-- Every two-sided inextendible future causal curve realizes every time value. -/
def HasCauchyRange (X : Spacetime S) (t : M → ℝ) : Prop :=
  ∀ (c : ℝ → M) (I : Set ℝ), IsInextendibleFutureCausal X c I →
    (t ∘ c) '' I = univ

def IsCauchyTimeFunction (X : Spacetime S) (t : M → ℝ) : Prop :=
  IsTimeFunction X t ∧ HasCauchyRange X t

/-- The intersection is counted in the manifold, so pauses at a point
contribute exactly one intersection point. -/
def IsCauchySlice (X : Spacetime S) (A : Set M) : Prop :=
  ∀ (c : ℝ → M) (I : Set ℝ), IsInextendibleFutureCausal X c I →
    ∃! p : M, p ∈ c '' I ∧ p ∈ A

/-- The scalar is intrinsically smooth and its gradient is everywhere past timelike. -/
def IsTemporalFunction (X : Spacetime S) (T : GlobalSmooth S) : Prop :=
  ∀ p : M, gradient X.metric.toPseudoMetric T p ∈ X.timeOrientation.past p

def IsCauchyTemporalFunction (X : Spacetime S) (T : GlobalSmooth S) : Prop :=
  IsTemporalFunction X T ∧ IsCauchyTimeFunction X T.val

/-- The gradient of a smooth step lies in the past timelike cone or is zero. -/
def HasPastTimelikeOrZeroGradient (X : Spacetime S) (u : GlobalSmooth S) : Prop :=
  ∀ p : M, gradient X.metric.toPseudoMetric u p = 0 ∨
    gradient X.metric.toPseudoMetric u p ∈ X.timeOrientation.past p

/-- A bounded smooth step from the past end at `a` to the future end at `b`,
with a past timelike gradient at each point of the test set `K`. -/
def IsSlabStep (X : Spacetime S) (t : M → ℝ) (a b : ℝ) (K : Set M)
    (u : GlobalSmooth S) : Prop :=
  MapsTo u.val univ (Icc (-1) 1) ∧
    (∀ p : M, t p ≤ a → u.val p = -1) ∧
    (∀ p : M, b ≤ t p → u.val p = 1) ∧
    HasPastTimelikeOrZeroGradient X u ∧
    ∀ p ∈ K, gradient X.metric.toPseudoMetric u p ∈ X.timeOrientation.past p

abbrev SameOrientedCurveType := type_of% (@SameOrientedCurve)
abbrev HasFutureCausalExtensionType := type_of% (@HasFutureCausalExtension)
abbrev HasPastCausalExtensionType := type_of% (@HasPastCausalExtension)
abbrev IsInextendibleFutureCausalType := type_of% (@IsInextendibleFutureCausal)
abbrev IsTimeFunctionType := type_of% (@IsTimeFunction)
abbrev HasCauchyRangeType := type_of% (@HasCauchyRange)
abbrev IsCauchyTimeFunctionType := type_of% (@IsCauchyTimeFunction)
abbrev IsCauchySliceType := type_of% (@IsCauchySlice)
abbrev IsTemporalFunctionType := type_of% (@IsTemporalFunction)
abbrev IsCauchyTemporalFunctionType := type_of% (@IsCauchyTemporalFunction)
abbrev HasPastTimelikeOrZeroGradientType := type_of% (@HasPastTimelikeOrZeroGradient)
abbrev IsSlabStepType := type_of% (@IsSlabStep)

end Specs.Geo0702.Causal.TimeFunctions
