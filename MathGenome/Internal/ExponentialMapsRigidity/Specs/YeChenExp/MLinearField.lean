import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field

open Set Function Filter MeasureTheory

namespace Specs.YeChenExp.MLinearField

open Base (planeArea)
open Specs.YeChenExp.Field (pullback)

/-- Preservation of a constant unit coefficient forces a real affine map on a domain. -/
def realAffine_of_constantField_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ) (ω : ℂ),
    D12Complex.IsDomain U → D12Complex.ConformalOn U f → ‖ω‖ = 1 →
    pullback f (fun _ => ω) =ᵐ[planeArea.restrict U] (fun _ => ω) →
    ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ EqOn f (fun z => (a : ℂ) * z + b) U

/-- A map transporting the fields straightened to the same unit coefficient is
real affine in the straightening coordinates. The two charts can coincide. -/
def realAffine_in_field_coordinates_type : Prop :=
  ∀ (U V U' V' : Set ℂ) (f h k h' k' : ℂ → ℂ) (ω : ℂ),
    D12Complex.IsDomain U →
    D12Complex.BiholomorphicPair U U' h k →
    D12Complex.BiholomorphicPair V V' h' k' →
    D12Complex.ConformalOn U f → MapsTo f U V → ‖ω‖ = 1 →
    pullback f (pullback h' (fun _ => ω)) =ᵐ[planeArea.restrict U]
      pullback h (fun _ => ω) →
    ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧
      EqOn (h' ∘ f ∘ k) (fun z => (a : ℂ) * z + b) U'

end Specs.YeChenExp.MLinearField
