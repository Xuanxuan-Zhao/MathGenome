import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRectangleDef
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section

namespace YeChenII.RtRectangleAverageSpec

open RtRectangleDefSpec
open Set
open scoped ContDiff

def offset (d : ℝ) (m : ℤ) : ℂ := (((m : ℝ) * d : ℝ) : ℂ)

def admissible (X d : ℝ) (z : ℂ) (m : ℤ) : Prop :=
  |z.re + (m : ℝ) * d| ≤ X / 2

def indices (X d : ℝ) (z : ℂ) : Finset ℤ := by
  classical
  let N : ℤ := ⌈2 * X / |d|⌉
  exact (Finset.Icc (-N) N).filter (admissible X d z)

def inverseDomain (X Y r d : ℝ) : Set ℂ :=
  (fun w : ℂ => w - (d : ℂ)) ⁻¹' trimmedRectangle X Y (r / 2)

def signedIterate (P Q : ℂ → ℂ) (m : ℤ) : ℂ → ℂ :=
  if 0 ≤ m then P^[m.toNat] else Q^[m.natAbs]

def denominator (X d : ℝ) (χ : ℝ → ℝ) (F : ℤ → ℂ → ℂ) (z : ℂ) : ℝ :=
  ∑ m ∈ indices X d z, χ (F m z).re

def coordinate (X d : ℝ) (χ : ℝ → ℝ) (F : ℤ → ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ m ∈ indices X d z, (χ (F m z).re : ℂ) * (F m z - offset d m)) /
    (denominator X d χ F z : ℂ)

structure LocalPowers (X Y r d ε C : ℝ) (P Q : ℂ → ℂ) : Prop where
  inverseHolomorphic : DifferentiableOn ℂ Q (inverseDomain X Y r d)
  inverseUnique : ∀ w ∈ inverseDomain X Y r d,
    ∃! u, u ∈ trimmedRectangle X Y 0 ∧
      ‖u - (w - (d : ℂ))‖ ≤ 2 * ε * |d| ∧ P u = w
  inverseChoice : ∀ w ∈ inverseDomain X Y r d,
    Q w ∈ trimmedRectangle X Y 0 ∧
      ‖Q w - (w - (d : ℂ))‖ ≤ 2 * ε * |d| ∧ P (Q w) = w
  holomorphic : ∀ z ∈ trimmedRectangle X Y r, ∀ m : ℤ, admissible X d z m →
    DifferentiableOn ℂ (signedIterate P Q m) (Metric.ball z (r / 4))
  orbit : ∀ z ∈ trimmedRectangle X Y r, ∀ m : ℤ, admissible X d z m →
    ∀ w ∈ Metric.ball z (r / 4), ∀ j : ℤ, min 0 m ≤ j → j ≤ max 0 m →
      signedIterate P Q j w ∈ trimmedRectangle X Y 0 ∧
      (j < 0 → signedIterate P Q (j + 1) w ∈ inverseDomain X Y r d) ∧
      ‖signedIterate P Q j w - w - offset d j‖ ≤ 2 * ε * |(j : ℝ) * d|
  valueBound : ∀ z ∈ trimmedRectangle X Y r, ∀ m : ℤ, admissible X d z m →
    ∀ w ∈ Metric.ball z (r / 4), ‖signedIterate P Q m w - w - offset d m‖ ≤ C * ε
  derivativeBound : ∀ z ∈ trimmedRectangle X Y r, ∀ m : ℤ, admissible X d z m →
    ‖deriv (signedIterate P Q m) z - 1‖ ≤ C * ε / r
  reindex : ∀ z ∈ trimmedRectangle X Y (2 * r), ∀ m : ℤ,
    admissible X d (P z) m → admissible X d z (m + 1) →
    signedIterate P Q m (P z) = signedIterate P Q (m + 1) z

def localPowers_type : Prop :=
  ∀ lower upper : ℝ, 0 < lower → lower ≤ upper →
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
      ∀ X Y r d ε P, RectangleSmallStep lower upper r₀ X Y r d ε P → 0 < ε →
        ∃ Q, LocalPowers X Y r d ε C P Q

structure SmoothCoordinate (X Y r d ε c C : ℝ) (P Θ T : ℂ → ℂ) : Prop where
  regular : ContDiffOn ℝ ∞ Θ (trimmedRectangle X Y r)
  openImage : IsOpen (Θ '' trimmedRectangle X Y r)
  inverseRegular : ContDiffOn ℝ ∞ T (Θ '' trimmedRectangle X Y r)
  leftInverse : LeftInvOn T Θ (trimmedRectangle X Y r)
  rightInverse : RightInvOn T Θ (Θ '' trimmedRectangle X Y r)
  imageContains : trimmedRectangle X Y (2 * r) ⊆ Θ '' trimmedRectangle X Y r
  valueBound : ∀ z ∈ trimmedRectangle X Y r, ‖Θ z - z‖ ≤ C * ε
  derivativeBound : ∀ z ∈ trimmedRectangle X Y r,
    ‖fderiv ℝ Θ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ C * ε / r
  stepMapsTo : MapsTo P (trimmedRectangle X Y (2 * r)) (trimmedRectangle X Y r)
  conjugacy : ∀ z ∈ trimmedRectangle X Y (2 * r), Θ (P z) = Θ z + (d : ℂ)

def rectangleAverage_type : Prop :=
  ∀ lower upper : ℝ, 0 < lower → lower ≤ upper →
    ∃ r₀ c C : ℝ, 0 < r₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ X Y r d ε P, RectangleSmallStep lower upper r₀ X Y r d ε P → 0 < ε →
        ∃ (Q : ℂ → ℂ) (χ : ℝ → ℝ) (T : ℂ → ℂ),
          LocalPowers X Y r d ε C P Q ∧
          ContDiff ℝ ∞ χ ∧
          (∀ x, 0 ≤ χ x ∧ |deriv χ x| ≤ C) ∧
          tsupport χ ⊆ Ioo (-(X / 3)) (X / 3) ∧
          (∀ x ∈ Icc (-(X / 4)) (X / 4), χ x = 1) ∧
          (∀ z ∈ trimmedRectangle X Y r,
            c / |d| ≤ denominator X d χ (signedIterate P Q) z) ∧
          SmoothCoordinate X Y r d ε c C P
            (coordinate X d χ (signedIterate P Q)) T

end YeChenII.RtRectangleAverageSpec
