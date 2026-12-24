import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClInduced
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClDescend
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Four

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace YeChenII.ClFourExampleSpec

open ClFlatSpec ClLattesSpec ClSignSpec
open RatdefsSpec (Rat ratIterate)
open DiskSpec (S disk PlaneSphereUnivalentOn planeArea sphericalArea)
open DegreeDefsSpec (localDegree criticalSet)
open CoefficientSpec (planeSphereBeltramiPull)
open CoefficientLawsSpec (coefficientPull)
open FieldSpec (BoundedSphereCoefficients)

/-- The degree-four example exists already on the square lattice. -/
def exists_flexible_degree_four_type : Prop :=
  ∃ (f : Rat 4) (p : FlexiblePresentation f),
    p.m = 2 ∧ p.lattice.carrier = Submodule.span ℤ ({1, Complex.I} : Set ℂ) ∧ p.beta = 0

/-- The exceptional branch value has four regular preimages. The other branch
values are exactly the critical values and their forward image supplies the
fourth point. -/
def flexible_doubling_branch_dynamics_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} (p : FlexiblePresentation f), p.m = 2 →
    let A := flatTorsion p.lattice 2
    let B := flatSignBranchValues p.lattice p.projection
    let b := p.projection p.beta
    d = 4 ∧ A.ncard = 4 ∧ B.ncard = 4 ∧
    (∀ u ∈ A, p.m • u + p.beta = p.beta) ∧
    f.val ⁻¹' {b} = B ∧ MapsTo f.val B B ∧
    (∀ x : S, localDegree f.val x = if f.val x ∈ B \ {b} then 2 else 1) ∧
    f.val '' criticalSet univ f.val = B \ {b} ∧
    f.val '' criticalSet univ f.val ⊂ B ∧
    f.val '' criticalSet univ f.val ∪ ratIterate f 2 '' criticalSet univ f.val = B

/-- The constant unit coefficient on the flat torus descends to an invariant
Julia coefficient whose winding-one locus is the set of branch values. -/
def flexible_doubling_winding_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} (p : FlexiblePresentation f), p.m = 2 →
    let B := flatSignBranchValues p.lattice p.projection
    DynSpec.juliaSet f = univ ∧
    ∃ (hd : 2 ≤ d) (v : BoundedSphereCoefficients),
      FieldsSpec.JuliaField hd f v.val ∧
      (∀ᵐ y ∂sphericalArea, ‖v y‖ = 1) ∧
      planeSphereBeltramiPull (p.projection ∘ flatProjection p.lattice) v =ᵐ[planeArea]
        (fun _ => 1) ∧
      ClOntoSpec.HasContinuousNonvanishingRepresentative v.val Bᶜ ∧
      ∃ k : S → ℤ,
        (∀ x, k x = 0 ∨ k x = 1) ∧ (∀ x, x ∈ B ↔ k x = 1) ∧
        ∀ (x : S) (a : ℂ → S) (R : ℝ),
          0 < R → a 0 = x → PlaneSphereUnivalentOn (disk 0 R) a →
          ∃ s : ℝ, 0 < s ∧ s ≤ R ∧
            ClWindingSpec.AngularModel (coefficientPull (M := .plane) (N := .sphere) a v.val)
              0 s (k x)

end YeChenII.ClFourExampleSpec
