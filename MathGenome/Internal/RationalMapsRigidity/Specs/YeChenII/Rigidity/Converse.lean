import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClExact
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Field
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section

open MeasureTheory Set

namespace YeChenII.ConverseSpec

open ClFlatSpec (flatProjection)
open ClLattesSpec (FlexiblePresentation FlexibleLattes)
open CoefficientSpec (planeSphereBeltramiPull)
open DiskSpec (planeArea)
open DynSpec (juliaSet)
open FieldSpec (BoundedSphereCoefficients juliaFieldSubspace)
open RatdefsSpec (Rat)

/-- For each presentation, descent identifies the complex constants with all
bounded Julia classes. A bounded sphere class is the descent of a given
constant exactly when its pullback to the universal plane cover is that
constant almost everywhere. -/
def flexiblePresentation_juliaFields_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {f : Rat d} (p : FlexiblePresentation f),
    juliaSet f = univ ∧
      ∃ e : ℂ ≃ₗ[ℂ] juliaFieldSubspace hd f,
        ∀ (c : ℂ) (v : BoundedSphereCoefficients),
          (planeSphereBeltramiPull (p.projection ∘ flatProjection p.lattice) v
            =ᵐ[planeArea] fun _ => c) ↔ (e c : BoundedSphereCoefficients) = v

/-- The complex dimension of the full space of invariant Julia classes. -/
def flexibleLattes_juliaField_finrank_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {f : Rat d}, FlexibleLattes f →
    Module.finrank ℂ (juliaFieldSubspace hd f) = 1

end YeChenII.ConverseSpec
