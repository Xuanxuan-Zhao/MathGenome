import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakCoordinates

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace Specs.YeChenExp.SmoothEnergy

open Base WeakData

/-- The chart expressions of the homeomorphism and its inverse are smooth
on their respective domains. -/
def IsSmoothSphereDiffeomorphism (H : Sphere ≃ₜ Sphere) : Prop :=
  (∀ c d, ContDiffOn ℝ ∞ (chartMap H c d) (chartMapDomain H c d)) ∧
  (∀ c d, ContDiffOn ℝ ∞ (chartMap H.symm c d) (chartMapDomain H.symm c d))

abbrev IsSmoothSphereDiffeomorphism_type := (Sphere ≃ₜ Sphere) → Prop

def beltrami_differential_bound_type : Prop :=
  ∀ (A : ℂ →L[ℝ] ℂ) (b : ℂ) (k : ℝ), k < 1 → ‖b‖ ≤ k →
    wirtingerBar (A 1) (A Complex.I) = b * wirtinger (A 1) (A Complex.I) →
    ‖A‖ ^ 2 ≤ ((1 + k) / (1 - k)) * A.det ∧
    ‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2 ≤ (((1 + k) / (1 - k)) + 1) * A.det

/-- In conformal coordinates the ratio of squared operator norm to
Jacobian agrees for a differential and its inverse. -/
def inverse_differential_distortion_type : Prop :=
  ∀ (A B : ℂ →L[ℝ] ℂ), B.comp A = ContinuousLinearMap.id ℝ ℂ →
    0 < A.det → ‖B‖ ^ 2 / B.det = ‖A‖ ^ 2 / A.det

def smooth_sphere_beltrami_distortion_type : Prop :=
  ∀ (H : Sphere ≃ₜ Sphere) (β : SphereBeltramiCoefficient) (k : ℝ),
    IsSmoothSphereDiffeomorphism H → OrientationPreserving H →
    SolvesSphereBeltrami H β → BeltramiBound β k → k < 1 →
    ∀ c d, ∀ᵐ z ∂planeArea.restrict (chartMapDomain H c d),
      ‖fderiv ℝ (chartMap H c d) z‖ ^ 2 ≤
        ((1 + k) / (1 - k)) * Jac (chartMap H c d) z

def smooth_sphere_beltrami_energy_type : Prop :=
  ∀ (H : Sphere ≃ₜ Sphere) (β : SphereBeltramiCoefficient) (k : ℝ),
    IsSmoothSphereDiffeomorphism H → OrientationPreserving H →
    SolvesSphereBeltrami H β → BeltramiBound β k → k < 1 →
    let E := ENNReal.ofReal (((1 + k) / (1 - k)) + 1) * sphericalArea Set.univ
    smoothSphericalDirichletEnergy H ≤ E ∧ smoothSphericalDirichletEnergy H.symm ≤ E

end Specs.YeChenExp.SmoothEnergy
