import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.AuxiliaryLength

set_option autoImplicit false

namespace Specs.Geo0702.Causal.ArcLength

open SmoothManifolds.AtlasData
open P202.MetricData P202.CurveData P202.CompleteExponentialData
open Specs.Geo0702.Causal.Conventions
open Set MeasureTheory

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- The length traversed from the starting parameter to (t). -/
noncomputable def accumulatedLength (h : RiemannianMetric S) (c : ℝ → M)
    (a t : ℝ) : ℝ :=
  ∫ r in a..t, speed h c r

/-- Factorization through the length parameter, including the ordered
surjection on every closed subarc. -/
def FactorsThroughLength (h : RiemannianMetric S) (c d : ℝ → M) (a b : ℝ) : Prop :=
  let s := accumulatedLength h c a
  0 ≤ s b ∧ ContinuousOn s (Icc a b) ∧ MonotoneOn s (Icc a b) ∧
  EqOn c (d ∘ s) (Icc a b) ∧
  (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
    s '' Icc u v = Icc (s u) (s v) ∧ c '' Icc u v = d '' Icc (s u) (s v)) ∧
  (∀ σ ∈ Icc 0 (s b), ∀ τ ∈ Icc 0 (s b), lengthDistance h (d σ) (d τ) ≤ |σ - τ|)

def LengthFactorization : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (h : RiemannianMetric S) (c : ℝ → M) (a b : ℝ),
    IsFutureCausalOn X.timeOrientation c a b →
    ∃ d : ℝ → M, FactorsThroughLength h c d a b

def ArcLengthReparametrization : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (h : RiemannianMetric S) (c : ℝ → M) (a b : ℝ),
    IsFutureCausalOn X.timeOrientation c a b →
    let s := accumulatedLength h c a
    ∃ d : ℝ → M,
      FactorsThroughLength h c d a b ∧ IsFutureCausalOn X.timeOrientation d 0 (s b) ∧
      (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
        lorentzianLength X.metric.toPseudoMetric d (s u) (s v) =
          lorentzianLength X.metric.toPseudoMetric c u v ∧
        (∫ t in (s u)..(s v), speed h d t) = ∫ t in u..v, speed h c t) ∧
      (¬ EqOn c (fun _ => c a) (Icc a b) → 0 < s b) ∧
      (0 < s b → ∀ᵐ t ∂volume.restrict (Ioo 0 (s b)), speed h d t = 1)

def ConstantSpeedReparametrization : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (h : RiemannianMetric S) (c : ℝ → M) (a b : ℝ),
    IsFutureCausalOn X.timeOrientation c a b →
    ∃ d : ℝ → M,
      IsFutureCausalOn X.timeOrientation d 0 1 ∧ d 0 = c a ∧ d 1 = c b ∧
      d '' Icc 0 1 = c '' Icc a b ∧
      lorentzianLength X.metric.toPseudoMetric d 0 1 =
        lorentzianLength X.metric.toPseudoMetric c a b ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 1), speed h d t = accumulatedLength h c a b) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        lengthDistance h (d u) (d v) ≤ accumulatedLength h c a b * |u - v|

end Specs.Geo0702.Causal.ArcLength
