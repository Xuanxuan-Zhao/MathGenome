import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.HolomorphicParameter
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

noncomputable section

open Set MeasureTheory D12Complex

namespace Specs.YeChenExp.ExpConjugacy

open Base WeakData Exp Julia Geometry
open Specs.YeChenExp.Field

/-- The line field has an everywhere bounded representative, and all its
scalar multiples satisfy the scaled bound and the pullback equation. -/
def invariant_line_field_coefficient_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ), c ≠ 0 → InvariantLineFieldOn (f c) (J c) μ →
    ∃ ν : ℂ → ℂ, ν =ᵐ[planeArea] μ ∧ IsMeasurableBeltrami ν ∧
      (∀ z, ‖ν z‖ ≤ 1) ∧
      ∀ t : ℂ, IsMeasurableBeltrami (fun z => t * ν z) ∧
        BeltramiBound (fun z => t * ν z) ‖t‖ ∧
        InvariantCoefficient (f c) (fun z => t * ν z)

/-- The normalized motions for the line field conjugate the exponential family
to itself, and their parameter is the holomorphic motion of the singular value. -/
def exp_normalized_conjugacy_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ), c ≠ 0 → InvariantLineFieldOn (f c) (J c) μ →
    let D := Metric.ball (0 : ℂ) 1
    ∃ H : ℂ → Sphere ≃ₜ Sphere,
      let L := fun t z => finiteCoordinate (H t (sphereFinite z))
      let M := fun t z => finiteCoordinate ((H t).symm (sphereFinite z))
      let c' := fun t => L t c
      H 0 = Homeomorph.refl Sphere ∧ c' 0 = c ∧
      (∀ z : ℂ, DifferentiableOn ℂ (fun t => L t z) D) ∧
      DifferentiableOn ℂ c' D ∧
      ∀ t ∈ D,
        IsNormalizedBeltramiSolution (fun z => t * μ z) (H t) ∧
        c' t ≠ 0 ∧
        PlaneHolomorphicCover univ ({0}ᶜ : Set ℂ) (fun z => L t (f c (M t z))) ∧
        SimplyConnectedSpace ℂ ∧
        ∀ z, L t (f c (M t z)) = f (c' t) z

end Specs.YeChenExp.ExpConjugacy
