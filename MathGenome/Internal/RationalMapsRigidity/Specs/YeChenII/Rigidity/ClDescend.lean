import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClSign
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClHaar
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Field

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace YeChenII.ClDescendSpec

open ClFlatSpec ClLattesSpec
open DiskSpec (planeArea)
open FieldSpec (BoundedSphereCoefficients)
open CoefficientSpec (planeSphereBeltramiPull sphereBeltramiPull sphereCoefficientInvariant)
open RatdefsSpec (Rat)

/-- Pullback and descent of bounded Beltrami classes for the quotient by negation.
The projection formula is tested after the plane covering, whose coordinate
changes are translations. The affine map on the torus acts by composition. -/
def flatBeltramiDescent_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} (p : FlexiblePresentation f)
    (b : Module.Basis (Fin 2) ℝ ℂ) (hb : Submodule.span ℤ (range b) = p.lattice.carrier),
    let ν := flatArea p.lattice b hb
    letI : DiscreteTopology p.lattice.carrier.toAddSubgroup := p.lattice.discrete
    letI : BorelSpace (FlatTorus p.lattice) := QuotientAddGroup.borelSpace
    ∃ (pull : BoundedSphereCoefficients →ₗ[ℂ] Lp ℂ ∞ ν)
      (desc : ℂ →ₗ[ℂ] BoundedSphereCoefficients),
      Function.Injective pull ∧
      (∀ v : BoundedSphereCoefficients,
        (fun z : ℂ => pull v (flatProjection p.lattice z)) =ᵐ[planeArea]
          planeSphereBeltramiPull (p.projection ∘ flatProjection p.lattice) v) ∧
      (∀ c : ℂ, (pull (desc c) : FlatTorus p.lattice → ℂ) =ᵐ[ν] fun _ => c) ∧
      (∀ c : ℂ, sphereCoefficientInvariant f.val (desc c).val) ∧
      (∀ v : BoundedSphereCoefficients, ∃ w : BoundedSphereCoefficients,
        (w : DiskSpec.S → ℂ) =ᵐ[DiskSpec.sphericalArea.restrict univ] sphereBeltramiPull f.val v ∧
        (pull w : FlatTorus p.lattice → ℂ) =ᵐ[ν]
          fun u => pull v (p.m • u + p.beta))

end YeChenII.ClDescendSpec
