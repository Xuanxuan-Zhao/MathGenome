import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClTransportWander
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClSection
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcvariation

open Set MeasureTheory
open scoped ENNReal

namespace YeChenII.ClWanderOperatorSpec

open DiskSpec (S planeArea sphericalArea unitDisk)
open RatdefsSpec (Rat)
open DynSpec (juliaSet)
open CoefficientSpec (planeSphereBeltramiPull sphereCoefficientInvariant sphereVectorIn)
open FieldSpec (BoundedSphereCoefficients)
open ClTransportWanderSpec (BoundedDiskCoefficients DiskChart WanderingTail entrySet)
open ClSectionSpec (holomorphicSections infinitesimalConjugacy vectorFieldSection)
open QcSpec (HasSphereVectorDbar)
open QcvariationSpec (solution vectorInChart)

/-- The wandering-tail deformation operator, with its invariant coefficient and
the chartwise modulus of its Cauchy vector field. -/
def wandering_operator_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (U : ℕ → Set S), WanderingTail f U →
    ∀ (g : ℂ → S) (h : S → ℂ), DiskChart (U 0) g h →
    ∃ (T : BoundedDiskCoefficients →ₗ[ℂ] BoundedSphereCoefficients)
      (A : BoundedDiskCoefficients →ₗ[ℂ] holomorphicSections f.val),
      (∀ ω : BoundedDiskCoefficients,
        let ν := T ω
        let V := solution ν
        sphereCoefficientInvariant f.val ν.val ∧
        (∀ᵐ x ∂sphericalArea.restrict (entrySet f U)ᶜ, ν x = 0) ∧
        (∀ᵐ x ∂sphericalArea.restrict (juliaSet f), ν x = 0) ∧
        (planeSphereBeltramiPull g ν =ᵐ[planeArea.restrict unitDisk] ω) ∧
        ‖ν‖ ≤ ‖ω‖ ∧
        (∀ c, Continuous (sphereVectorIn c V)) ∧
        HasSphereVectorDbar univ V ν.val ∧
        (A ω).val = infinitesimalConjugacy f.val (vectorFieldSection V)) ∧
      ∀ (e : OpenPartialHomeomorph S ℂ),
        (∀ p ∈ e.source, GermSpec.ConformalChartAt (M := .sphere) e p) →
        ∀ K : Set ℂ, IsCompact K → K ⊆ e.target → ∃ C > 0, ∃ δ > 0,
          ∀ (ω : BoundedDiskCoefficients) (z w : ℂ), z ∈ K → w ∈ K →
            0 < dist z w → dist z w < δ →
            ‖vectorInChart e (solution (T ω)) z - vectorInChart e (solution (T ω)) w‖ ≤
              C * ‖ω‖ * dist z w * (1 + |Real.log (dist z w)|)

end YeChenII.ClWanderOperatorSpec
