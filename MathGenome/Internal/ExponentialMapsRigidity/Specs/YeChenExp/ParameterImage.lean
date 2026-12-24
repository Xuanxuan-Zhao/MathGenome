import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

noncomputable section

open Set MeasureTheory D12Complex

namespace Specs.YeChenExp.ParameterImage

open Base WeakData Exp Julia
open Specs.YeChenExp.Field

/-- The normalized deformation has a nonzero first-order parameter derivative
and its parameter image is open. -/
def parameter_image_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ), c ≠ 0 → InvariantLineFieldOn (f c) (J c) μ →
    let D := Metric.ball (0 : ℂ) 1
    ∃ (H : ℂ → Sphere ≃ₜ Sphere) (V : SphereVectorField),
      let L := fun t z => finiteCoordinate (H t (sphereFinite z))
      let c' := fun t => L t c
      H 0 = Homeomorph.refl Sphere ∧ c' 0 = c ∧
      (∀ t ∈ D, IsNormalizedBeltramiSolution (fun z => t * μ z) (H t) ∧
        c' t ≠ 0 ∧ ∀ z, L t (f c z) = f (c' t) (L t z)) ∧
      ContinuousSphereVectorField V ∧ SobolevSphereVectorField V ∧
      VectorDbarEquation V μ ∧ NormalizedVectorField V ∧
      (∀ z, HasDerivAt (fun t => L t z) (V.finite z) 0) ∧
      HasDerivAt c' (V.finite c) 0 ∧
      (∀ z, V.finite (f c z) =
        deriv (f c) z * V.finite z + V.finite c * Complex.exp z) ∧
      V.finite c ≠ 0 ∧
      DifferentiableOn ℂ c' D ∧
      (∃ s ∈ D, c' s ≠ c' 0) ∧ IsOpen (c' '' D) ∧ c ∈ c' '' D

/-- A continuous motion from the identity commuting with the exponential
map fixes every periodic point, and hence the Julia set. -/
def commuting_motion_fixes_julia_type : Prop :=
  ∀ (c : ℂ) (L : ℂ → ℂ → ℂ), c ≠ 0 →
    let D := Metric.ball (0 : ℂ) 1
    L 0 = id →
    (∀ z, ContinuousOn (fun t => L t z) D) →
    (∀ t ∈ D, Continuous (L t)) →
    (∀ t ∈ D, ∀ z, L t (f c z) = f c (L t z)) →
    ∀ t ∈ D,
      (∀ p z, PeriodicPoint c p z → L t z = z) ∧ EqOn (L t) id (J c)

/-- A normalized solution that fixes the Julia set has identity differential
there almost everywhere. For an invariant line field this forces the
deformation parameter to be zero. -/
def fixed_julia_solution_type : Prop :=
  ∀ (c t : ℂ) (μ : ℂ → ℂ) (H : Sphere ≃ₜ Sphere),
    let L := fun z => finiteCoordinate (H (sphereFinite z))
    IsNormalizedBeltramiSolution (fun z => t * μ z) H →
    EqOn L id (J c) →
    (∀ᵐ z ∂planeArea.restrict (J c),
      HasFDerivAt L (ContinuousLinearMap.id ℝ ℂ) z) ∧
    (InvariantLineFieldOn (f c) (J c) μ → t = 0)

end Specs.YeChenExp.ParameterImage
