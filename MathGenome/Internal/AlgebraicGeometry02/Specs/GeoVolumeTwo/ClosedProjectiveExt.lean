import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ProjectiveSheafExt
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CanonicalCM
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (P)
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality (CanonicalTwist structuralMap)
open Specs.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction (ClosedAdjunction)
open SchemeFoundations.LineBundleSpecs (ModuleStalk StalkRing)
open AdvCommAlg.Gorenstein.ConcentratedChangeOfRings (coefficient)
open GeoVolumeTwo
universe u
namespace Specs.GeoVolumeTwo.ClosedProjectiveExt

def result : Prop :=
  ∀ (S : CommRingCat.{u}) [IsRegularLocalRing S] (N : ℕ) (M : ProjectiveComparison S N)
    (X : Scheme.{u}) (i : X ⟶ P M.p) [IsClosedImmersion i],
    ∃ J : ClosedAdjunction i, letI := J.additiveRight
      ∀ q : ℕ, IsCoherent ((J.right.rightDerived q).obj (CanonicalTwist M)) ∧ ∀ x : X,
        Nonempty (ModuleStalk ((J.right.rightDerived q).obj (CanonicalTwist M)) x ≃ₗ[StalkRing x]
          coefficient (i.stalkMap x).hom (ModuleCat.of (StalkRing (i x)) (StalkRing (i x))) q)
end Specs.GeoVolumeTwo.ClosedProjectiveExt
