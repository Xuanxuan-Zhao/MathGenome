import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClSection
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcweak
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Maps

open MeasureTheory Set
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII.ClChainSpec

open DiskSpec QcSpec QcweakSpec CoefficientSpec RatdefsSpec
open ClSectionSpec (sectionIn vectorFieldSection infinitesimalConjugacy holomorphicSections)

def conformal_vector_dbar_type : Prop :=
  ∀ (g : OpenPartialHomeomorph ℂ ℂ) {X ν : ℂ → ℂ},
    ConformalPlaneCoordinate g → HasWeakDbar g.target X ν →
    HasWeakDbar g.source (fun z => X (g z) / deriv g z)
      (fun z => ν (g z) * (star (deriv g z) / deriv g z))

def infinitesimal_dbar_type : Prop :=
  ∀ (g : OpenPartialHomeomorph ℂ ℂ) {X Y μ ν : ℂ → ℂ},
    ConformalPlaneCoordinate g →
    HasWeakDbar g.source X μ → HasWeakDbar g.target Y ν →
    HasWeakDbar g.source (fun z => Y (g z) - deriv g z * X z)
      (fun z => ν (g z) * star (deriv g z) - deriv g z * μ z)

/-- In any regular source and target charts, with the coordinate expression restricted
to an open neighborhood on which it is a conformal isomorphism. -/
def section_dbar_type : Prop :=
  ∀ (f : S → S), SphereHolomorphicOn univ f →
    ∀ (X : SphereVectorField) (ν : SphereCoefficient univ),
      HasSphereVectorDbar univ X ν →
      ∀ (c d : SphereCoordinate) (g : OpenPartialHomeomorph ℂ ℂ),
        ConformalPlaneCoordinate g →
        g.source ⊆ sphereMapCoordinateDomain univ f c d →
        EqOn g (QcSpec.sphereMapIn f c d) g.source →
        HasWeakDbar g.source
          (sectionIn f c d (infinitesimalConjugacy f (vectorFieldSection X)))
          (fun z => sphereCoefficientIn d ν (g z) * star (deriv g z) -
            deriv g z * sphereCoefficientIn c ν z)

def section_holomorphic_iff_invariant_type : Prop :=
  ∀ {n : ℕ} (f : Rat n) (X : SphereVectorField) (ν : SphereCoefficient univ),
    (∀ c, ContinuousOn (sphereVectorIn c X) (sourceCoordinateDomain univ c)) →
    HasSphereVectorDbar univ X ν →
    (infinitesimalConjugacy f.val (vectorFieldSection X) ∈ holomorphicSections f.val ↔
      sphereCoefficientInvariant f.val ν)

end YeChenII.ClChainSpec
