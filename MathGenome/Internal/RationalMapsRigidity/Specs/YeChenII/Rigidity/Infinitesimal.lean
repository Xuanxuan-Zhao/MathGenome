import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClSection
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields

open MeasureTheory Set
open D12Complex (SphereCoordinate)

namespace YeChenII.InfinitesimalSpec

open DiskSpec (sphericalArea)
open RatdefsSpec (Rat)
open DynSpec (fatouSet)
open CoefficientSpec (SphereVectorField SphereCoefficient sphereVectorIn)
open QcSpec (sourceCoordinateDomain HasSphereVectorDbar)
open ClSectionSpec (SectionAlong vectorFieldSection holomorphicSections
  infinitesimalConjugacy infinitesimalConjugacyDirections)
open FieldsSpec (JuliaField)

/-- The bounded weak antiholomorphic derivative of a transverse infinitesimal
conjugacy that is holomorphic on the Fatou set is a nonzero Julia field. -/
def infinitesimalJuliaField_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (X : SphereVectorField)
    (ν : SphereCoefficient univ) (δf : SectionAlong f.val),
    (∀ c : SphereCoordinate,
      ContinuousOn (sphereVectorIn c X) (sourceCoordinateDomain univ c)) →
    (∀ c : SphereCoordinate,
      AnalyticOnNhd ℂ (sphereVectorIn c X) (sourceCoordinateDomain (fatouSet f) c)) →
    HasSphereVectorDbar univ X ν →
    (∃ M : ℝ, ∀ᵐ p ∂sphericalArea, ‖ν p‖ ≤ M) →
    δf ∈ holomorphicSections f.val →
    infinitesimalConjugacy f.val (vectorFieldSection X) = δf →
    δf ∉ infinitesimalConjugacyDirections f.val →
    JuliaField hd f ν ∧ ν ≠ 0

end YeChenII.InfinitesimalSpec
