import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.ProjectivePlaneOrientationCover
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.TwistedPoincareDuality

/-! Integral (co)homology of the geometric real projective plane. -/

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains P202Specs.LocalOrientation
open Top03Specs.ProjectivePlaneOrientationCover
open Top03Specs.OrientationSheetExactSequences

noncomputable section

namespace Top03Specs.ProjectivePlaneLocalGroups

abbrev OrdinaryH (j : ℤ) := homology ℤ ℤ (TopCat.of Plane) j
abbrev TwistedH (j : ℤ) := TwistedFundamentalClass.TwistedHomology manifold j
abbrev OrdinaryCoh (j : ℤ) := P202Specs.CohomologyPairs.ordinaryCohomology ℤ ℤ (TopCat.of Plane) j
abbrev TwistedCoh (j : ℤ) := (LocalSingular.cochains (orientation manifold)).homology j
abbrev SphereH (j : ℤ) := homology ℤ ℤ (TopCat.of Sphere) j

/-- The map on ordinary singular homology induced by the actual homeomorphism. -/
abbrev coverHomologyIso (e : Sphere ≃ₜ IntegralCover manifold) (j : ℤ) :
    SphereH j ≅ TwistedFundamentalClass.CoverHomology manifold j :=
  (homologyFunctor ℤ ℤ j).mapIso (TopCat.isoOfHomeo e)

namespace Expected

/-- Sheet-crossing loops exist at every basepoint and act by the sign. -/
def orientationTransport : Prop := antipodalLoops ∧ monodromy

def ordinaryHomology : Prop :=
  Nonempty (OrdinaryH 0 ≃ₗ[ℤ] ℤ) ∧ Nonempty (OrdinaryH 1 ≃ₗ[ℤ] ZMod 2) ∧
    IsZero (OrdinaryH 2)

def twistedHomology : Prop :=
  Nonempty (TwistedH 0 ≃ₗ[ℤ] ZMod 2) ∧ IsZero (TwistedH 1) ∧
    Nonempty (TwistedH 2 ≃ₗ[ℤ] ℤ)

def ordinaryCohomology : Prop :=
  Nonempty (OrdinaryCoh 0 ≃ₗ[ℤ] ℤ) ∧ IsZero (OrdinaryCoh 1) ∧
    Nonempty (OrdinaryCoh 2 ≃ₗ[ℤ] ZMod 2)

def twistedCohomology : Prop :=
  IsZero (TwistedCoh 0) ∧ Nonempty (TwistedCoh 1 ≃ₗ[ℤ] ZMod 2) ∧
    Nonempty (TwistedCoh 2 ≃ₗ[ℤ] ℤ)

/-- The canonical twisted class is a generator and maps to the sphere's
fundamental class under the sheet inclusion and the geometric identification. -/
def fundamentalGenerator : Prop :=
  ∀ (D : AbsoluteData manifold) {A' : Manifold 2 (IntegralCover manifold)}
    (o : Orientation ℤ A'),
    A'.atlas = OrientedCoverManifold.liftedAtlas manifold →
    OrientedCoverManifold.LiftsGenerator manifold D.projectionContinuous o.val →
    ∀ (e : Sphere ≃ₜ IntegralCover manifold),
      (∀ x, OrientationSignSystem.projection manifold (e x) = q x) →
      PushesOrientation e →
      ∃ μ : SphereH 2, IsGenerator ℤ μ ∧
        P202Specs.CompactOrientation.HasLocalValues ℤ sphereOrientation.val Set.univ
          (P202Specs.CompactOrientation.absoluteToSupported ℤ Sphere 2 μ) ∧
        (coverHomologyIso e 2).hom μ =
          TwistedFundamentalClass.signedInclusion D 2
            (TwistedFundamentalClass.Expected.fundamentalClassValue D o) ∧
        IsGenerator ℤ (TwistedFundamentalClass.Expected.fundamentalClassValue D o)

end Expected
end Top03Specs.ProjectivePlaneLocalGroups
