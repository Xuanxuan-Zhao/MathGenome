import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SpaceCurveData

/-! The Frenet equations on a real curve interval, with within-interval
derivatives at its included endpoints. -/

namespace Specs.Geo0701.FrenetEquations

open SpaceCurveData
open scoped ContDiff Matrix

def FrenetDataSmooth : Prop :=
  ∀ {I : Set ℝ} {γ : ℝ → Vec3},
    IsDifferentiationInterval I → SmoothOn I γ →
    (∀ t ∈ I, 0 < curvature I γ t) →
    ContDiffOn ℝ ∞ (curvature I γ) I ∧ SmoothOn I (normal I γ) ∧
      SmoothOn I (binormal I γ) ∧ ContDiffOn ℝ ∞ (torsion I γ) I

def FrenetFramePositiveOrthonormal : Prop :=
  ∀ {I : Set ℝ} {γ : ℝ → Vec3},
    IsDifferentiationInterval I → SmoothOn I γ → IsUnitSpeedOn I γ →
    (∀ t ∈ I, 0 < curvature I γ t) →
    ∀ t ∈ I, IsPositiveOrthonormalFrame (frenetFrame I γ t)

def FrenetEquationsOn : Prop :=
  ∀ {I : Set ℝ} {γ : ℝ → Vec3},
    IsDifferentiationInterval I → SmoothOn I γ → IsUnitSpeedOn I γ →
    (∀ t ∈ I, 0 < curvature I γ t) →
    ∀ t ∈ I,
      derivWithin (tangent I γ) I t = curvature I γ t • normal I γ t ∧
      derivWithin (normal I γ) I t =
        (-curvature I γ t) • tangent I γ t + torsion I γ t • binormal I γ t ∧
      derivWithin (binormal I γ) I t = (-torsion I γ t) • normal I γ t

def FrenetFrameEquation : Prop :=
  ∀ {I : Set ℝ} {γ : ℝ → Vec3},
    IsDifferentiationInterval I → SmoothOn I γ → IsUnitSpeedOn I γ →
    (∀ t ∈ I, 0 < curvature I γ t) →
    ∀ t ∈ I, derivWithin (frenetFrame I γ) I t =
      frenetFrame I γ t * frenetMatrix (curvature I γ t) (torsion I γ t)

def ThirdColumnEqCrossProduct : Prop :=
  ∀ {F : Mat3}, IsPositiveOrthonormalFrame F →
    (fun i => F i 2) = crossProduct (fun i => F i 0) (fun i => F i 1)

end Specs.Geo0701.FrenetEquations
