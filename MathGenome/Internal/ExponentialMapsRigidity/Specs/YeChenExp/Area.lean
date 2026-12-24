import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set Function
open scoped ENNReal

namespace Specs.YeChenExp.Area

open Specs.YeChenExp.Base (planeArea Jac)

/-- A holomorphic map carries every planar null subset of its domain to a null set. -/
def image_null_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), D12Complex.HolomorphicOn U f →
    ∀ s ⊆ U, planeArea s = 0 → planeArea (f '' s) = 0

/-- Each component contains a point with value different from the value at its mark. -/
def preimage_null_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), D12Complex.HolomorphicOn U f →
    (∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, f y ≠ f x) →
    ∀ s : Set ℂ, planeArea s = 0 → planeArea (U ∩ f ⁻¹' s) = 0

/-- The hypotheses hold for a local homeomorphism on the open domain `U`. -/
def measurable_image_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → ContinuousOn f U →
    (∀ x ∈ U, ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ InjOn f V) →
    ∀ s ⊆ U, MeasurableSet s → MeasurableSet (f '' s)

/-- Derivatives within the piece also allow a map restricted from a smooth chart
to be used on a completed set with empty interior. -/
def area_substitution_type : Prop :=
  ∀ (s : Set ℂ) (f : ℂ → ℂ) (f' : ℂ → ℂ →L[ℝ] ℂ),
    NullMeasurableSet s planeArea →
    (∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) → InjOn f s →
    NullMeasurableSet (f '' s) planeArea ∧
      ∀ w : ℂ → ℝ≥0∞,
        (∫⁻ y in f '' s, w y ∂planeArea) =
          ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * w (f x) ∂planeArea

def plane_change_type : Prop :=
  ∀ (U s : Set ℂ) (f : ℂ → ℂ),
    DifferentiableOn ℝ f U → IsOpen U → s ⊆ U →
    NullMeasurableSet s planeArea → InjOn f s →
    ∀ w : ℂ → ℝ≥0∞,
      (∫⁻ y in f '' s, w y ∂planeArea) =
        ∫⁻ x in s, ENNReal.ofReal |Jac f x| * w (f x) ∂planeArea

def conformal_change_type : Prop :=
  ∀ (U s : Set ℂ) (f : ℂ → ℂ),
    D12Complex.HolomorphicOn U f → s ⊆ U →
    NullMeasurableSet s planeArea → InjOn f s →
    ∀ w : ℂ → ℝ≥0∞,
      (∫⁻ y in f '' s, w y ∂planeArea) =
        ∫⁻ x in s, ENNReal.ofReal (‖deriv f x‖ ^ 2) * w (f x) ∂planeArea

/-- The multiplicity counts points of the source union over a target point. -/
def weighted_partition_bound_type : Prop :=
  ∀ (s : ℕ → Set ℂ) (f : ℂ → ℂ) (B : Set ℂ) (K : ℕ) (w : ℂ → ℝ≥0∞),
    Pairwise (Disjoint on s) →
    (∀ i, NullMeasurableSet (f '' s i) planeArea) → NullMeasurableSet B planeArea →
    f '' (⋃ i, s i) ⊆ B → Measurable w →
    (∀ y, ({x ∈ ⋃ i, s i | f x = y} : Set ℂ).encard ≤ K) →
    (∑' i, ∫⁻ y in f '' s i, w y ∂planeArea) ≤
      (K : ℝ≥0∞) * ∫⁻ y in B, w y ∂planeArea

def weighted_partition_eq_type : Prop :=
  ∀ (s : ℕ → Set ℂ) (f : ℂ → ℂ) (w : ℂ → ℝ≥0∞),
    Pairwise (Disjoint on s) →
    (∀ i, NullMeasurableSet (f '' s i) planeArea) → InjOn f (⋃ i, s i) →
    (∑' i, ∫⁻ y in f '' s i, w y ∂planeArea) =
      ∫⁻ y in f '' (⋃ i, s i), w y ∂planeArea

end Specs.YeChenExp.Area
