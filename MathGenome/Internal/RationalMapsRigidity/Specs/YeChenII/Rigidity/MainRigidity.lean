import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Converse
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClSign

open MeasureTheory Set

noncomputable section

namespace YeChenII.MainRigiditySpec

open ClFlatSpec (flatProjection)
open ClLattesSpec (FlexibleLattes FlexiblePresentation)
open ClSignSpec (flatSignLocalDegree)
open CoefficientSpec (planeSphereBeltramiPull)
open DiskSpec (S planeArea)
open DynSpec (juliaSet)
open FieldSpec (BoundedSphereCoefficients juliaFieldSubspace)
open RatdefsSpec (Rat)

/-- Measurable rigidity for rational maps of degree at least two. In each
flexible presentation, the linear equivalence takes a constant coefficient
to its descent, characterized by pullback to the universal plane cover. -/
def main_rigidity_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d),
    (¬ FlexibleLattes f → juliaFieldSubspace hd f = ⊥) ∧
    (FlexibleLattes f → juliaSet f = univ ∧
      Module.finrank ℂ (juliaFieldSubspace hd f) = 1) ∧
    ∀ p : FlexiblePresentation f,
      d = p.m.toNat ^ 2 ∧
      (∀ y : S, (p.projection ⁻¹' {y}).Finite ∧
        (∑ᶠ u : p.projection ⁻¹' {y}, flatSignLocalDegree p.lattice u.val) = 2) ∧
      ∃ e : ℂ ≃ₗ[ℂ] juliaFieldSubspace hd f,
        ∀ (c : ℂ) (v : BoundedSphereCoefficients),
          (planeSphereBeltramiPull (p.projection ∘ flatProjection p.lattice) v
            =ᵐ[planeArea] fun _ => c) ↔ (e c : BoundedSphereCoefficients) = v

end YeChenII.MainRigiditySpec
